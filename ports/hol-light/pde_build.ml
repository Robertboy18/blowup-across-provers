(* Load the port in one HOL Light process so the shared library is loaded once. *)
let pde_port_dir = try Sys.getenv "PDE_HOL_LIGHT_PORT" with Not_found -> Sys.getcwd();;
let pde_load name = needs (Filename.concat pde_port_dir name);;

needs "Autoformalization/fourier_transform.ml";;

List.iter pde_load
  ["pde_hilbert.ml";
   "pde_fourier_l2.ml";
   "pde_l2_hilbert.ml";
   "pde_poisson.ml";
   "pde_l2_ops.ml";
   "pde_lean.ml";
   "pde_nonlinear_heat.ml";
   "pde_pv.ml";
   "pde_degregorio.ml";
   "pde_stretching.ml";
   "pde_gclm.ml";
   "pde_poisson_pv.ml";
   "pde_solutions.ml"];;
