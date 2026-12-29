import IdentityGenerator.RelationalLaws
import IdentityGenerator.QuarterTurn
import IdentityGenerator.CayleyDickson
import IdentityGenerator.HopfAndSedenions
import IdentityGenerator.G2AndProjections
import IdentityGenerator.NoisyChannel

/-!
# Identity Generator — Minimal 6-Layer Pure Lean 4 Core Formalization

Zero Mathlib. Zero external dependencies. Zero `sorry`. Zero custom axioms.
Zero `Classical.choice` or `propext` across all 313 core theorems (306/313 literally axiom-free;
only 7 function-equality theorems use `Quot.sound` via `funext`).

Every layer asks **one single question**:
  *"What is the minimum needed to recover identity — to extract the information
    relevant to this layer of the interaction net?"*

An "observer" here is not a mystical agent outside reality (`observer_inside_world`),
but the **silently implied orthogonal reference / compatible measurement setup**
held fixed whenever any thing is named or measured.

1. `IdentityGenerator.RelationalLaws` (**17 theorems, zero axioms**):
   Law 1 (Existence is Interaction: one connected web, observer inside reality) &
   Law 2 (Coherence Requires Directionality: directed loops resolve static Liar
   and Lawvere diagonal walls; memory requires state; order requires breaking
   commutativity).
2. `IdentityGenerator.QuarterTurn` (**42 theorems: 38 zero-axiom, 4 `Quot.sound` (`funext`); imports `RelationalLaws`**):
   Minimum to recover ONE distinction: unique minimum admissible order `k = 4`
   (`1`, `S⁰`, `C₃` fail; distinction + non-collapsing step + exact opposition
   ↔ `4 ≤ k ∧ 2 ∣ k`), exact orthonormal measurement frame `x = ⟨e,x⟩e + ⟨Je,x⟩Je`
   & Parseval conservation, linearization ↔ perpendicularity (`T_e S¹ = span(Je)`),
   canonical symplectic 2-form `ω(u, v) = ⟨Ju, v⟩`, forced complex multiplication,
   loop arithmetic tied to Law 2 (`quarterTurn_eq_iterateRef`), and executable
   compilers (`compileBool`, `compileMulti`, `compileTuringStep`) for every
   Boolean function and Turing step.
3. `IdentityGenerator.CayleyDickson` (**104 theorems, zero axioms; imports `QuarterTurn`**):
   Minimum to recover interaction ORDER (`4D`, `S³`) and CONTEXT/GROUPING (`8D`, `S⁷`)
   without losing lengths: exact bridge `cd1_eq_quarterTurn`, 3-line doubling rule
   `CD`, universal `cdConj_mul`, `cd_mul_conj_self` (`x·x̄ = ‖x‖²·1` at every depth),
   `cd_parallelogram`, universal triadic axis doubling (`1+1+1=3 → 3+1+3=7 → 7+1+7=15`),
   Hurwitz–Albert doubling uniqueness (`≤ 8D`) AND **two-reference doubling uniqueness**
   (`two_reference_doubling_unique` + `cd_two_reference_consistent_all`, surviving at `16D+`),
   order-to-grouping bridge (`cd_order_iff_next_grouping`: `(ab)ℓ = a(bℓ) ↔ ab = ba`),
   Hopf reference invariance (`hopf_relative_invariant`: `(pr)·conj(qr) = p·conj(q)`),
   sharp Hurwitz dichotomies (`↔ n ≤ 3`), Moufang identities at `8D`, and qualitative
   closure at `16D`.
4. `IdentityGenerator.HopfAndSedenions` (**87 theorems, zero axioms; imports `CayleyDickson`**):
   Minimum to recover identity when ONE reference hits a blind spot (`16D`, `S¹⁵`)
   and across arbitrary composite nets (`2^{k+3}`): unified Hopf maps, universal
   `2^k`-reference conservation & exact decoding (`decode_readings_exact`,
   `readings_determine_int_state`), worst-case necessity of every scheduled view
   (`worst_case_every_sign_necessary`), exact `2`-observer reversal (`two_observer_recovery_iff_hurwitz`),
   32D non-orthogonal recovery witness, the exact `1/2`-balance iff orthogonality theorem
   (`observers_orthogonal_iff_balanced`), `16 = 8 + 4 + 4` anti-associative kernel (for purely
   imaginary perpendicular `1/2`-balanced zero divisors), observer–object complementarity
   duality (`A'·X' = (A·X)'`), quadratic `2 ↔ 1/2` orthogonality, Cayley circle equivalence
   (`|1 - 1/ρ|² = 1 ↔ 2 Re(ρ) = 1`), and **Noiseless Dimensional Folding & Perturbation
   Propagation** across `S¹ → S³ → S⁷ → S¹⁵ → 2^{k+3}` (`noise_exact_propagation_s1`,
   `noise_exact_propagation_s3`, `noise_single_step_recovery_s3`, `noise_swap_preserves_re_s3`,
   `noise_unit_edit_trace_s3`, `noise_exact_propagation_s7`, `noise_single_step_recovery_s7`,
   `hyperdim_noise_propagation_all`, `noise_chain_propagation_all`,
   `every_sign_pair_necessary_16d`, `any_block_folding_decoder`,
   `decode_any_block_exact`, `pathion_mod5_decoder_separation`).
5. `IdentityGenerator.G2AndProjections` (**50 theorems: 47 zero-axiom, 3 `Quot.sound` (`funext`); imports `HopfAndSedenions`**):
   Upper closure (`G₂ = Aut(𝕆) ↔` `16D` zero-divisor pairs over `ℤ`, stabilizer chain
   `G₂ ⊃ SU(3) ⊃ SU(2) ≅ S³ ⊃ {1}`) and concrete projections from the same tower:
   bits `S⁰`, scalar arithmetic `R ↪ CD R n`, Clifford `Cl(0, 2)` & `Cl(0, 7)` spinor
   action, `Spin(3) → SO(3)` action, `so(3)` Lie bracket + Jacobi, `3 + 1` Minkowski
   interval & `SL(2, ℂ)` preservation via `J₂(CD R 1)`, isometric Euclidean embedding
   `R^m ↪ CD R m`, and universal finite group orthogonal embedding `G ↪ O(|G|)`.
6. `IdentityGenerator.NoisyChannel` (**13 theorems, zero axioms; imports `HopfAndSedenions`**):
   External additive channel noise (`Y_s = O_s(A)·X + E_s`), Pythagorean signal-plus-noise
   channel energy, discrete Cauchy–Schwarz, worst-case zero-amplification stability even on
   zero divisors (`‖∑ conj(O_s(A))·E_s‖² ≤ 2^k ‖A‖² ∑ ‖E_s‖²`), exact `1 / 2^k` (`3k` dB)
   orthogonal noise averaging, multi-block algebraic syndrome error detection, 4-source
   error budget (`F23`), constructive Level B meaning preservation (`F24`), and Level C
   feedback calibration contraction (`F25`).
-/
