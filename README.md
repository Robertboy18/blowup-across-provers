# Two blowups in five provers

Two explicit blowup theorems from [BlowupZoo](https://github.com/lean-dojo/BlowupZoo), our ladder of PDE blowup
results in Lean, ported to Rocq, HOL Light, HOL4 and Mizar. Each port proves both theorems in full, with no extra
hypotheses and nothing beyond the prover's standard axioms.

The ports were written by AI coding agents using the port tools of [ITPEval](https://github.com/lean-dojo/ITPEval).
A separate agent reviewed each main statement, and the definitions it relies on, against the Lean source, and every
port passes ITPEval's audit from a fresh clone of this repository.

## The two theorems

**The vortex stretching model** of Constantin, Lax and Majda (1985), a one-dimensional model of vortex stretching in
the 3D Euler equations:

$$
\omega_t=(H\omega)\,\omega,\qquad u_x=H\omega,
$$

with $H$ the Hilbert transform on $\mathbb{R}$. For $A>0$ and $c>0$, put $b(t)=c-At/2$. Then

$$
\omega(x,t)=\frac{-Ax}{x^2+b(t)^2},\qquad u(x,t)=A\arctan\frac{x}{b(t)}
$$

is a classical solution on $[0,2c/A)$. The velocity stays bounded by $A\pi/2$, while $\max|\omega|$ and $u_x(0,t)$
blow up at $T=2c/A$ like the solution $w$ of $w'=w^2$. In Lean this is `Stretching.blowup`.

**The generalized CLM model with $a=1/2$**, where transport comes in at half strength:

$$
\omega_t+\tfrac12u\,\omega_x=u_x\,\omega,\qquad u_x=H\omega.
$$

Here a double pole in the complex plane balances transport and stretching, and the explicit solution

$$
\omega(x,t)=-\frac{2Ky}{(y^2+b(t)^2)^2},\qquad u(x,t)=\frac{Ky}{b(t)(y^2+b(t)^2)},\qquad
y=x-x_0,\quad b(t)=\Bigl(b_0^3-\frac{3Kt}{8}\Bigr)^{1/3}
$$

blows up exactly self-similarly at $T=8b_0^3/(3K)$, with length scale $(T-t)^{1/3}$. The theorem also gives the
principal-value formula for $u_x$, $\max|\omega|=\sqrt3\,w(t)$, $u_x(x_0,t)=\tfrac83w(t)$, the finite kinetic energy
$\int u^2=\tfrac{4\pi K}{3}w(t)$ and the self-similar profile. In Lean this is `GeneralizedCLM.blowup`.

## The hard part is a definition

The formulas are explicit, so most of each proof is calculus. What makes it interesting is "$u_x=H\omega$". In the
Lean statement it means that at every time, $u_x$ is the Hilbert transform of $\omega$ in $L^2(\mathbb{R})$, the
Fourier multiplier $-i\,\mathrm{sgn}\,\xi$. Mathlib builds the $L^2$ Fourier transform through Schwartz functions and
tempered distributions. So before any of the explicit computations, each port had to set up the Fourier transform on
$L^2(\mathbb{R})$, the Hilbert transform and the Poisson kernel pairs, and the four ports did it in quite different
ways:

| Prover | The $L^2$ Fourier transform | What is proved about it |
|---|---|---|
| HOL Light | by duality with Schwartz functions, as in Mathlib, on HOL Light's own Fourier transform library | exists and is unique for every $L^2$ function |
| HOL4 | the $L^2$ limit of the Fourier integrals over $[-n,n]$ (Rudin, *Real and Complex Analysis*, 9.13) | unique, and the Plancherel inequality on $L^1\cap L^2$ |
| Mizar | the same limit | unique, and the Plancherel inequality on $L^1\cap L^2$ |
| Rocq | the standard library has no measure theory, so an $L^2$ function is given by approximants of its Fourier transform | the correspondence with Mathlib's $L^2$ is Plancherel's theorem, argued in `ports/rocq/PDEFourier.v` |

So the HOL Light port is the most complete. In HOL4 and Mizar, that the limit exists for *every* $L^2$ function is
Plancherel's theorem, which these two ports don't prove yet; for the functions in the two theorems they compute the
limits explicitly. In Rocq the correspondence itself is the unproved step.

## Results

| Prover | Version | Audit | Build | Axioms the two theorems rest on |
|---|---|---|---|---|
| Rocq | 9.3.0, Coqtail `356a9959` | passed | 2 min | the Rocq standard library's classical reals (`sig_forall_dec`, `sig_not_dec`), excluded middle and functional extensionality |
| HOL Light | 3.2.0 (`47e1591`) | passed | 35 min | only HOL Light's three axioms (infinity, choice, extensionality), with no open hypotheses |
| HOL4 | `1c803b0` | passed | 5 min | HOL4 has no axiom query; the build and the scan for new axioms pass |
| Mizar | 8.1.15, MML 5.106.1517 | passed | 3 min | Mizar has no axiom query; the build and the scan pass |

Each port has an ITPEval ledger, `ports/<prover>/port.json`, listing the Lean declarations the two theorems need, the
target declaration for each, and an independent review of every main statement and the definitions it uses. The
audit builds the port from scratch, checks that the reviewed statements are still in the files, scans for omitted
proofs and new axioms, and asks Rocq and HOL Light which axioms the main theorems rest on.

## The Lean reference

[lean-dojo/BlowupZoo](https://github.com/lean-dojo/BlowupZoo) at `5fc473b5` (Lean v4.36.0, Mathlib v4.36.0), with
PDEAtlas, SymLean and FloatLib at the commits its `lake-manifest.json` pins. Both theorems rest only on Lean's three
standard axioms. Outside Mathlib, level 3 of the ladder (vortex stretching) uses 67 declarations and level 3.5 uses
380, and the two statements mean 34 definitions. The lists are in `lean4/evidence/`, and `lean4/scripts/` has the
Lean scripts that produced them.

## Reproducing things

Install [ITPEval](https://github.com/lean-dojo/ITPEval) and the four provers (`itpeval install rocq hol4 hol-light
mizar`), fetch the Lean sources for reading, and run the audit of each port from the repository root:

```bash
lean4/fetch-reference.sh
itpeval port audit --ledger ports/rocq/port.json
itpeval port audit --ledger ports/hol-light/port.json
itpeval port audit --ledger ports/hol4/port.json
itpeval port audit --ledger ports/mizar/port.json
```

The native builds alone are `bash ports/rocq/build.sh` (it fetches and patches the pinned Coqtail),
`ports/hol-light/build.sh`, `ports/mizar/verify.sh`, and Holmake in `ports/hol4` with the targets listed in its
ledger.

If you'd like to add your prover, the ledgers and the lists in `lean4/evidence/` show where to start :)

## License

Apache 2.0, like BlowupZoo.
