/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/. */
use abra_core::FileData;
use abra_core::OsFileProvider;
#[cfg(unix)]
use std::os::unix::process::ExitStatusExt;
use std::path::PathBuf;
use std::process::{Command, exit};
use utils::tempfile::TempFile;

mod generated;
use generated::*;

#[derive(Debug)]
struct Args {
    file: String,
    modules: Option<String>,
    import_dir: Option<String>,
    check: bool,
    assembly: bool,
    build: bool,
    target: Option<String>,
    linker: Option<PathBuf>,
    output: Option<String>,
    debug_log: bool,
    vm: bool,
    abra_program_args: Vec<String>,
}

impl Args {
    fn parse() -> Result<Self, lexopt::Error> {
        use lexopt::prelude::*;

        let mut file = None;
        let mut modules = None;
        let mut import_dir = None;
        let mut check = false;
        let mut assembly = false;
        let mut build = false;
        let mut target = None;
        let mut linker = None;
        let mut output = None;
        let mut debug_log = false;
        let mut vm = false;
        let mut abra_program_args = Vec::new();
        let mut parser = lexopt::Parser::from_env();

        while let Some(arg) = parser.next()? {
            match arg {
                Long("standard-modules") => {
                    modules = Some(parser.value()?.parse()?);
                }
                Short('i') | Long("import-dir") => {
                    import_dir = Some(parser.value()?.parse()?);
                }
                Short('c') | Long("check") => {
                    check = true;
                }
                Short('a') | Long("assembly") => {
                    assembly = true;
                }
                Short('b') | Long("build") => {
                    build = true;
                }
                Long("target") => {
                    target = Some(parser.value()?.parse()?);
                }
                Long("linker") => {
                    linker = Some(PathBuf::from(parser.value()?));
                }
                Short('o') | Long("output") => {
                    output = Some(parser.value()?.parse()?);
                }
                Long("debug-log") => {
                    debug_log = true;
                }
                Long("vm") => {
                    vm = true;
                }
                Short('h') | Long("help") => {
                    print_help();
                    exit(0);
                }
                Value(val) => {
                    file = Some(val.parse()?);
                    // Everything after <FILE> is forwarded to the script
                    for raw in parser.raw_args()? {
                        abra_program_args.push(raw.to_string_lossy().into_owned());
                    }
                    break;
                }
                _ => return Err(arg.unexpected()),
            }
        }

        if target.is_some() || linker.is_some() {
            if !build {
                return Err("--target and --linker require --build".into());
            }
            if check || assembly {
                return Err(
                    "--target and --linker cannot be combined with --check or --assembly".into(),
                );
            }
        }

        let Some(file) = file else {
            print_help();
            exit(0);
        };

        Ok(Args {
            file,
            modules,
            import_dir,
            check,
            assembly,
            build,
            target,
            linker,
            output,
            debug_log,
            vm,
            abra_program_args,
        })
    }
}

use std::io::IsTerminal;

fn c(code: &str) -> &str {
    let use_color = std::io::stdout().is_terminal();

    if use_color { code } else { "" }
}

fn print_help() {
    let title = c("\x1b[38;2;230;100;230m");
    let cyan = c("\x1b[38;2;100;230;230m");
    let bold = c("\x1b[1m");
    let reset = c("\x1b[0m");

    println!(
        "{title}{bold}Usage:{reset} {cyan}abra [OPTIONS] <FILE> [ARGS]...{reset}

{title}{bold}Arguments:{reset}
    {cyan}<FILE>{reset}    The main Abra file to compile and execute
    {cyan}[ARGS]{reset}    Arguments for the Abra program

{title}{bold}Options:{reset}
    {cyan}-h, --help{reset}                         Print help
    {cyan}-c, --check{reset}                        Check for errors without compiling and running
    {cyan}-i, --import-dir <DIRECTORY>{reset}       Provide an import directory

{title}{bold}Additional options:{reset}
    {cyan}--standard-modules <DIRECTORY>{reset}     Override the default standard modules directory
    {cyan}-a, --assembly{reset}                     Print the assembly for the Abra program
    {cyan}-b, --build{reset}                        Compile the program to an executable
    {cyan}-o, --output{reset}                       Specify output file for native executable
    {cyan}--target <TRIPLE>{reset}                  Target triple (when using --build)
    {cyan}--linker <PATH>{reset}                    Override the linker (when using --build)

    {cyan}--debug-log{reset}                        Enable internal debug logging (debug builds only)
    {cyan}--vm{reset}                               Compile-then-run using the bytecode virtual machine"
    );
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    // Parse args using lexopt logic
    let args = match Args::parse() {
        Ok(a) => a,
        Err(err) => {
            let red = c("\x1b[38;2;230;100;100m");
            let bold = c("\x1b[1m");
            let reset = c("\x1b[0m");
            eprintln!("{red}{bold}error:{reset} {}", err);
            print_help();
            exit(1);
        }
    };

    utils::log::DEBUG_LOG.store(args.debug_log, std::sync::atomic::Ordering::Relaxed);

    let mut source_files = Vec::new();

    let main_file_path: PathBuf = args.file.clone().into();

    source_files.push(FileData::new_simple(
        "prelude.abra".into(),
        abra_core::prelude::PRELUDE.to_string(),
    ));

    let standard_modules_dir: PathBuf = match &args.modules {
        Some(standard_modules) => {
            let current_dir = std::env::current_dir().expect("Can't get current directory.");
            current_dir.join(standard_modules)
        }
        None => abra_core::install::standard_modules_dir(),
    };

    let mut import_dirs = vec![];
    if let Some(import_dir) = &args.import_dir {
        import_dirs.push(PathBuf::from(import_dir));
    }

    let main_file_dir = if main_file_path.is_absolute() {
        main_file_path.parent().unwrap()
    } else {
        &std::env::current_dir()?.join(main_file_path.parent().unwrap())
    };
    let file_provider =
        OsFileProvider::new(main_file_dir.into(), standard_modules_dir, import_dirs);

    let main_file_name = main_file_path.file_name().unwrap().to_str().unwrap();

    if args.check {
        match abra_core::check(main_file_name, file_provider) {
            Ok(_) => {
                let green = c("\x1b[38;2;100;230;100m");
                let reset = c("\x1b[0m");
                eprintln!("{green}Passed{reset}");
                return Ok(());
            }
            Err(err) => {
                err.emit();
                exit(1);
            }
        }
    }

    if args.assembly {
        match abra_core::compile_and_dump_assembly(main_file_name, file_provider) {
            Ok(_) => return Ok(()),
            Err(err) => {
                err.emit();
                exit(1);
            }
        }
    }

    if args.vm {
        match abra_core::compile_bytecode(main_file_name, file_provider) {
            Ok(program) => {
                let mut runtime = abra_core::vm::Runtime::new(program);
                loop {
                    let status = runtime.run_n_steps(100);
                    if let Some(code) = status.is_done() {
                        if code == 0 {
                            return Ok(());
                        } else {
                            exit(code as i32);
                        }
                    }
                    if let Some(error) = status.error() {
                        eprint!("{error}");
                        exit(1);
                    }
                    // handle pending host functions
                    for thread in runtime.iter_threads_mut() {
                        if let Some(pending_host_func) = thread.get_pending_host_func() {
                            let host_func_args: HostFunctionArgs =
                                HostFunctionArgs::from_vm(&mut *thread, pending_host_func);
                            match host_func_args {
                                HostFunctionArgs::GetArgs => {
                                    HostFunctionRet::GetArgs(args.abra_program_args.clone())
                                        .into_vm(&mut *thread);
                                }
                            }
                        }
                    }
                }
            }
            Err(err) => {
                err.emit();
                exit(1);
            }
        }
    }

    // compile to native
    let tempfile = (!args.build).then(TempFile::new);
    let output_file = if args.build {
        match args.output {
            Some(s) => PathBuf::new().join(s),
            None => PathBuf::new().join(main_file_name).with_extension(""),
        }
    } else {
        tempfile.as_ref().unwrap().path.clone()
    };
    let options = abra_core::NativeOptions {
        target: args.target,
        linker: args.linker,
    };
    match abra_core::compile_to_native_with_options(
        main_file_name,
        file_provider,
        &output_file,
        &options,
    ) {
        Ok(_) => {}
        Err(err) => {
            err.emit();
            drop(tempfile);
            exit(1);
        }
    }

    if !args.build {
        let mut command = Command::new(&output_file);
        command.args(&args.abra_program_args);

        fn run_native(command: &mut Command) -> std::io::Result<std::process::ExitStatus> {
            #[cfg(unix)]
            {
                use signal_hook::{consts::SIGINT, consts::SIGTERM, iterator::Signals};

                let mut signals = Signals::new([SIGINT, SIGTERM])?;
                let mut child = command.spawn()?;
                loop {
                    for signal in signals.pending() {
                        unsafe { libc::kill(child.id() as libc::pid_t, signal) };
                    }
                    if let Some(status) = child.try_wait()? {
                        return Ok(status);
                    }
                    std::thread::sleep(std::time::Duration::from_millis(10));
                }
            }

            #[cfg(not(unix))]
            command.status()
        }

        let status = run_native(&mut command);
        drop(tempfile);

        let status = status?;

        #[cfg(unix)]
        let code = status
            .code()
            .unwrap_or_else(|| status.signal().map_or(1, |signal| 128 + signal));

        #[cfg(not(unix))]
        let code = status.code().unwrap_or(1);

        exit(code);
    }

    Ok(())
}
