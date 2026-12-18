(* fpyc reads an FpyE program and writes an LLVM module.
   Compiler.compile, which is extracted from Rocq, does all of the work. This file only
   reads and writes the files. *)

let usage = "usage: fpyc [-c CHANNELS] [-o OUTPUT] PROGRAM"

let read_file path = In_channel.with_open_bin path In_channel.input_all

(* Rocq strings are extracted as lists of characters *)
let to_rocq s = List.init (String.length s) (String.get s)
let of_rocq l = String.of_seq (List.to_seq l)

let fail file msg =
  Printf.eprintf "%s: %s\n" file (of_rocq msg);
  exit 1

let () =
  let channels = ref None and output = ref None and program = ref None in
  Arg.parse
    [ ("-c", Arg.String (fun f -> channels := Some f),
       "CHANNELS  the telemetry channels: a number and a type on each line, such as 7 I64");
      ("-o", Arg.String (fun f -> output := Some f),
       "OUTPUT  where to write the LLVM IR (default: standard output)") ]
    (fun f -> program := Some f)
    usage;
  match !program with
  | None -> prerr_endline usage; exit 2
  | Some program ->
    let channels_file = Option.value !channels ~default:"channels" in
    let channels_text = match !channels with Some f -> read_file f | None -> "" in
    (match Compiler.compile (to_rocq channels_text) (to_rocq (read_file program)) with
     | Compiler.Compiled llvm ->
       (match !output with
        | None -> print_string (of_rocq llvm)
        | Some f -> Out_channel.with_open_bin f (fun oc -> output_string oc (of_rocq llvm)))
     | Compiler.ChannelsError msg -> fail channels_file msg
     | Compiler.ProgramError msg -> fail program msg)
