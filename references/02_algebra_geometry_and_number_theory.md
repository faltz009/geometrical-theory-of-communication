# 02 — Algebra, Geometry & Number Theory

### Rotations, Division Algebras, Fibrations & Symmetry
- **Leonhard Euler** (1748) — *Introductio in analysin infinitorum*: the exponential map `e^{iθ}`, Euler's identity `e^{iπ} + 1 = 0`, and the closed-loop helix.
- **Carl Friedrich Gauss** (1827) & **Pierre Ossian Bonnet** (1848) — Intrinsic curvature and holonomy around closed loops.
- **William Rowan Hamilton** (1843) — Discovery of quaternions (`ℍ`, `S³`, `3 + 1` non-commutative associative rotations); **Ken Shoemake** (1985), *"Animating Rotation with Quaternion Curves"* (*SIGGRAPH*).
- **Arthur Cayley** (1845) & **Leonard E. Dickson** (1919) — Octonions (`𝕆`) and the Cayley–Dickson doubling construction.
- **Felix Klein** (1872) — *Erlangen Program*: defining a geometry by what stays invariant under its transformation group.
- **Sophus Lie** (1870s) & **Hermann Weyl** (1929) — Continuous symmetry groups (`U(1)`, `SU(2)`, `SU(3)`) and gauge invariance.
- **Henri Poincaré** (1881, 1890, 1892, 1902), **Heinrich Bruns** (1887), & **Ivar Bendixson** (1901) — Planar limit cycles (why 2D cannot sustain chaos while 3D can), three-body non-integrability, and *Science and Hypothesis*.
- **Adolf Hurwitz** (1898) — *"Über die Composition der quadratischen Formen von beliebig vielen Variablen"* (*Nachr. Ges. Wiss. Göttingen*): composition algebras exist only in dimensions `1, 2, 4, 8`.
- **Emmy Noether** (1918) — *"Invariante Variationsprobleme"* (*Nachr. Ges. Wiss. Göttingen*): every continuous symmetry yields a conservation law.
- **Heinz Hopf** (1931, 1935) — The nested Hopf fibrations (`S¹ → S³ → S²`, `S³ → S⁷ → S⁴`, `S⁷ → S¹⁵ → S⁸`).
- **Raoul Bott** (1959) — 8-fold Bott periodicity of real Clifford algebras `Cl(0, n)` (anchored here by `clifford_cl07_from_octonions`).
- **J. Frank Adams** (1960) — *"On the Non-Existence of Elements of Hopf Invariant One"* (*Annals of Mathematics* 72): only `S¹, S³, S⁷, S¹⁵` admit Hopf-invariant-one fibrations.
- **Joseph Liouville** (1855) & **Vladimir I. Arnold** (1963) — Action-angle tori for integrable Hamiltonian systems.
- **Richard Montgomery** (1996) — *"The Geometric Phase of the Three-Body Problem"* (*Nonlinearity* 9): shape sphere and Hopf circle fibration.
- **Ilan Doron-Arad & Elchanan Mossel** (Dec 14, 2026; [arXiv:2612.22767](https://arxiv.org/abs/2612.22767)) — *"The Three-Body Problem is Computationally Hard"* (Lean-verified): proving Newtonian three-body prediction is `PSPACE`-hard, marking the sharp computational jump from integrable two-body closure to multi-body dynamics.

### Sedenions, Zero Divisors & `G₂`
- **Daniel K. Biss, J. Daniel Christensen, Daniel Dugger & Daniel C. Isaksen** (2007/2009) — *"Large Annihilators in Cayley–Dickson Algebras II"* (*Boletín de la Sociedad Matemática Mexicana*; [arXiv:0905.2987](https://arxiv.org/abs/0905.2987)): exact `4 + 8 + 4` spectrum (Prop. 3.10 & Prop. 7.4) and `O(log d / d)` worst-case rank scaling past `8D`.
- **Silvio Reggiani** (2024) — *"The Geometry of Sedenion Zero Divisors"* ([arXiv:2411.18881](https://arxiv.org/abs/2411.18881)): characterization of the `16D` zero-divisor locus (`Re u = Re v = 0`, `u ⊥ v`, `‖u‖ = ‖v‖`) and its correspondence with `G₂ = Aut(𝕆)` (`G₂ / SU(2)`).

### Complex Analysis, Zeta & the Nov–Dec 2026 Formalization Wave
- **Augustin-Louis Cauchy** (1814), **Bernhard Riemann** (1851, 1859), **Jacques Hadamard** (1896), & **Charles Jean de la Vallée Poussin** (1896) — Analytic continuation of `ζ(s)` and the Prime Number Theorem.
- **André Weil** (1940–1948) — Proof of the Riemann Hypothesis for curves over finite fields via intersection geometry on `C × C`.
- **Jeffrey C. Lagarias** (1999) — *"On a Positivity Property of the Riemann `ξ`-Function"* (*Acta Arithmetica* 89): `Re(ξ'(s)/ξ(s)) > 0` for `Re(s) > 1/2` `⟺` RH.
- **Levent Alpöge & Claude** (Nov 20, 2026) — Machine-checked Lean 4 formalization of the Riemann Hypothesis and Generalized Riemann Hypothesis (`CocoSgt/riemann-hypothesis-lean`, `eitamatgithub/rh-proof-lab`); streamlined in **`lsernau/grh-lean`** (Luke Sernau et al. — CM-curve $S^1$ tight frames `TightFrames.lean`, seesaw paired frames `SeesawIdentity.lean`, and `1/2`-balanced definite lifts).
- **Alpöge–Anonymous–Claude** (Dec 14, 2026) — 41-theorem Lean 4 formalization in Arakelov / Diophantine geometry (`abc`, Mordell, Faltings, Vojta; verified & de-obfuscated in `AndrewVSutherland/alpoge-anon-claude`, `MichaelDevine/Alpoge-Anonymous-Claude`, `lsernau/abc-lean`).
- **Anonymous (`constantterm/gln`)** (Dec 25/29, 2026) — 18.2M-line Lean 4 formalization for $\mathrm{GL}_n$ Langlands reciprocity, Grand RH, and Ramanujan–Selberg (attributed to the same Alpöge–Anonymous–Claude lineage; local `S³` factors and quaternionic quarter-turn positivity `J² = -I`, `ω(u, v) = ⟨Ju, v⟩` in `Challenge.lean`, `ZerosArePoints₂.quaternions`).
- **OpenAI (`openai/math`)** (Dec 2026) — *Arithmetic Tensor Geometry*: geometric pricing of shared tensor indices across Euclidean and adelic places for ERH, `abc`, Schanuel, BSD, and matrix multiplication bounds (independent analyses: **Pengbin Feng**, *"Arithmetic Tensor Geometry and the Cost of Sharing Information"*, [arXiv:2612.21913](https://arxiv.org/abs/2612.21913); **Tokuhiro Eto**, *"The Integers We Thought We Knew: Arithmetic Tensor Geometry through the Proofs of Alpöge and OpenAI"*, [arXiv:2612.39031](https://arxiv.org/abs/2612.39031)).
