# Noiseless Dimensional Folding, Noisy Channels & Limits of Observer Irreducibility

**How discrete identity survives across arbitrarily long compositions, arbitrarily many dimensions (`S¹ → S³ → S⁷ → S¹⁵ → 2ⁿ`), and external additive channel noise — and the exact algebraic limits of what a single observer can see or check.**

![Noiseless dimensional folding: difference (90 degrees) and sameness (symmetry) closing into Euler's minimal loop, stacking through 2D, 4D, 8D, and 16D under one shared scalar 1, recovering 100% across 16D zero divisors with two complementary views, folding both views into a single pole, unfolding back out without loss, and repeating recursively at 32D and any 2^n dimension](folding-demo.webp)

*Interactive responsive canvas (`16:9` desktop & `9:16` mobile portrait, scrub bar & chapter jumps): [folding-demo.html](folding-demo.html) (`Space` to pause, `← / →` to step, `?ratio=9:16` for vertical preview, `?t=seconds` to freeze any frame).*

All algebraic results below are machine-checked in pure Lean 4 with **literally zero Lean axioms** across [../IdentityGenerator/CayleyDickson.lean](../IdentityGenerator/CayleyDickson.lean) (`104/104`), [../IdentityGenerator/HopfAndSedenions.lean](../IdentityGenerator/HopfAndSedenions.lean) (`87/87`), and [../IdentityGenerator/NoisyChannel.lean](../IdentityGenerator/NoisyChannel.lean) (`22/22`) — **213 / 213 axiom-free** — and numerically verified across `S³`, `S⁷`, `16D`, `32D`, and `64D` in [verify_folding.py](verify_folding.py).

---

## Five Laws of Observer Irreducibility (Plain Summary)

Think of an **observer** as a reference lens `A` interacting with a state `X` to produce a reading `A · X`. Across all `2ⁿ` dimensions, everything proved here reduces to five laws:

1. **`8D` is the single-observer ceiling — not the end of the algebra.** Preserving distinguishability against just two fixed references (`1` and `ℓ`) forces the Cayley–Dickson rule and stays `100%` consistent to infinity (`two_reference_doubling_unique`, `cd_two_reference_consistent_all`). What terminates at `8D` is **single-observer irreducibility**: `8D` (`S¹ → S³ → S⁷`) is the largest world a single perspective can read with zero blind spots. Past `8D`, multi-observer reality is mathematically forced.
2. **`8D` survives as the universal atomic decoding tile inside every `2ⁿ` space.** Above `8D`, a single worst-case observer's visibility collapses exponentially to `4n - 4 = O(log d)` dimensions, forcing any recovery scheme to use at least $\Omega(d / \log d)$ views. Yet every single `8D` octonionic block embedded anywhere inside `CD_{k+3}` retains all four alternativity cancellations across the entire `2^{k+3}` space (`embedBlock_alternativity_cancel`). Splitting a `d`-dimensional world into `d / 8 = 2ᵏ` sign-flipped views folds the full state cleanly through **any** nonzero `8D` block (`any_block_folding_decoder`), and `d / 8` is worst-case sharp (`worst_case_every_sign_necessary`).
3. **Forced redundancy costs zero energy — signal and noise split at `90°`.** Under external additive noise `Y_s = O_s(A)X + E_s`, the reading space splits orthogonally into valid codewords (`1` part out of `2ᵏ`) and rejected pure noise (`2ᵏ - 1` parts out of `2ᵏ`). Linear decoding (`decodeReadings`) is the **unique least-squares / maximum-likelihood orthogonal projector** even on zero divisors (`decodeReadings_pythagorean_and_least_squares`), converting the `2ᵏ` views 1-for-1 into `1 / 2ᵏ` (`3k` dB) noise rejection (**`0 dB` energy penalty**).
4. **Irreducibility ⟺ Uncheckability.** Comparing any two `8D` block decodings cancels `X` identically and gives a complete parity certificate (`all_blockSyndromes_zero_iff_codeword`). A corruption on a single observer escapes every cross-block check **if and only if** that observer is strictly necessary — the sole witness to a distinction invisible to all other observers (`irreducibility_uncheckability_duality`). **Overlap = verifiability; sole-witness irreducibility = uncheckability.**
5. **Blind spot ≠ decoder collapse ≠ true information loss.** A single view can miss a subspace (`A · X = 0`, recovered by complementary views); a global decoder can collapse to zero (`40 Z ≡ 0 mod 5` in `32D`) while `100%` of the state remains intact in the raw readings and recovers through an `8D` block (`pathion_mod5_decoder_separation`); and only genuine rank collapse (`mod 2`) destroys information irreversibly.

---

## 1. The Preservation Law Across Dimensions (`S¹ → S³ → S⁷ → S¹⁵ → 2ⁿ`)

Every discrete identity rests on **difference** (`90°` perpendicularity, so moving one quantity does not blend into another) and **sameness** (symmetry, returning whole to the same reference). Closed together, they form Euler's minimal loop (`S¹`).

Each doubling pairs two complete copies of the previous whole under **one shared multiplicative identity (`1`)**, turning the second component's scalar reference `90°` into the new perpendicular direction `ℓ` separating them (`1 + 1 → 3 + 1 → 7 + 1 → 15 + 1 → ⋯`). In [CayleyDickson.lean](../IdentityGenerator/CayleyDickson.lean), `two_reference_doubling_unique` and `cd_two_reference_consistent_all` prove that requiring states indistinguishable relative to the two fixed references `f ∈ {1, ℓ}` to stay indistinguishable under any common interaction (`x ⊥ f ⇒ xz ⊥ fz ∧ zx ⊥ zf`) **uniquely forces the Cayley–Dickson multiplication rule** `(a + bℓ)(c + dℓ) = (ac - d̄b) + (da + bc̄)ℓ` — and stays `100%` consistent at every depth `16D, 32D, 64D, ...` to infinity, even after global norm multiplicativity ends at `8D`.

Across that tower, exact identity preservation unfolds in one sequence indexed by `k = max(0, n - 3)`:

| Rung | Structure (`+1` shared scalar) | Views (`2ᵏ`) | Exact Sensitivity & Recovery Law | What Becomes Distinguishable |
|---|---|---|---|---|
| **`S¹` (`2D`)** | `1` dir `+ 1` scalar | **`1`** (`k = 0`) | `‖(Lg)R - (Lg')R‖² = ‖g - g'‖²` (`noise_exact_propagation_s1`) | State edits; order swaps invisible (`ab = ba`) |
| **`S³` (`4D`)** | `3` dirs `+ 1` scalar | **`1`** (`k = 0`) | `‖(Lg)R - (Lg')R‖² = ‖g - g'‖²`, `P̄(Pg) = g` (`noise_exact_propagation_s3`) | **+ Order swaps** (`Re = 0`) vs. insertions/deletions (`T = ±D`) |
| **`S⁷` (`8D`)** | `7` dirs `+ 1` scalar *(Hurwitz ceiling)* | **`1`** (`k = 0`) | **Both** `(Lg)R` and `L(gR)` preserve `‖g - g'‖²`; `P̄(Pg) = (gP)P̄ = g` (`noise_exact_propagation_s7`) | **+ Context / grouping** changes (`(Lg)R ≠ L(gR)`) |
| **`S¹⁵` (`16D`)** | `15` dirs `+ 1` scalar *(zero divisors)* | **`2`** (`k = 1`) | Single view blinds `4/16` (`A · B = 0`); `2` complementary views recover `100%` (`sedenion_2observer_recovery`) | **+ Complementarity** (`16 = 8 ⊕ 4 ⊕ 4` erasure code) |
| **`2^{k+3}D` (`32D, 64D, …`)** | `(2^{k+3}-1)` dirs `+ 1` scalar | **`2ᵏ`** *(sharp worst-case min)* | `∑ ‖O_s(A)Δ‖² = 2ᵏ‖A‖²‖Δ‖²`, two-sided chains `= (2ᵏ)²‖L‖²‖R‖²‖Δ‖²`, Any-Block fold-back to `8D` | **Recursive noiseless folding**: any preserved `2ⁿ` identity folds into `1` pole and unfolds untouched |

- **Up to `8D` (`k = 0`, `1` view):** Global norm composition (`‖xy‖² = ‖x‖²‖y‖²`) holds without blind spots, so a single unit composition preserves every perturbation's exact squared length and inverts individual steps directly.
- **Past `8D` (`k ≥ 1`, `2ᵏ` views):** Zero divisors appear (`A · B = 0` with `A, B ≠ 0`), blinding up to `2ⁿ - 4n + 4` dimensions of any single view. Flipping the sign of each doubling above `8D` (`(u, v) ↦ (u, -v)`) generates `2ᵏ` views `{O_s(A)}` of the same reference `A` that restore exact norm conservation, exact linear state recovery, and zero-amplification stability against external channel noise.
- **Recursive closure:** Because any preserved `2ⁿ` identity can serve as a single symbol (`1`) on a fresh `S¹` loop — free to pair at `90°` (`i`) with another identity — spaces of arbitrary dimension `2ⁿ` fold cleanly into one pole and unfold back out with zero loss.

---

## 2. Single-View Preservation Below `8D` (`S¹ → S³ → S⁷`, `k = 0`)

Up to the `8D` Hurwitz ceiling (`n = 1, 2, 3`), every unit-norm composition preserves exact Euclidean discrepancy with zero decay and zero blow-up ([HopfAndSedenions.lean](../IdentityGenerator/HopfAndSedenions.lean)):

| Theorem | Level | Exact Statement | Operational Meaning |
|---|---|---|---|
| `noise_exact_propagation_s1` | `S¹` (`2D`) | `‖(Lg)R - (Lg')R‖² = ‖g - g'‖²` | Exact perturbation propagation on the minimal loop (`ab = ba` hides swaps). |
| `noise_exact_propagation_s3` | `S³` (`4D`) | `‖(Lg)R - (Lg')R‖² = ‖g - g'‖²` | Exact propagation across ordered sequences of arbitrary length (verified over `1,000,000` steps in `verify_folding.py`). |
| `noise_single_step_recovery_s3` | `S³` (`4D`) | `P̄ · (P · g) = g` | Adjacent stored prefixes recover every individual step (`O(log n)` binary search locates a single edit; `m` checkpoints narrow it to `⌈n/m⌉`). |
| `noise_swap_preserves_re_s3` | `S³` (`4D`) | `Re(ab) = Re(ba)` | Reordering two factors leaves the real trace untouched (`Re(ab - ba) = 0`). |
| `noise_unit_edit_trace_s3` | `S³` (`4D`) | `‖g - 1‖² = 2(1 - Re g)` | Insertions/deletions shift the real trace proportionally (`T = ±D`), separating **missing/added** (`T ≠ 0`) from **reordered** (`T = 0`) edits. |
| `noise_exact_propagation_s7` | `S⁷` (`8D`) | `‖(Lg)R - (Lg')R‖² = ‖g - g'‖²` **and** `‖L(gR) - L(g'R)‖² = ‖g - g'‖²` | Even without associativity, **both** groupings preserve exact perturbation size in one view — while changing grouping (`(Lg)R ≠ L(gR)`) itself becomes detectable. |
| `noise_single_step_recovery_s7` | `S⁷` (`8D`) | `P̄ · (P · g) = g` **and** `(g · P) · P̄ = g` | Octonion alternativity retains exact two-sided step inversion right up to `8D`. |

*(Scope boundary: at `S³`, a single final product preserves exact magnitude for one substitution, while distinct histories can share the same endpoint — e.g. commuting swaps or `ij = k = (-i)(-j)` — which is why locating *where* an edit happened requires stored prefixes/checkpoints.)*

---

## 3. Folded Preservation Past `8D` (`S¹⁵ → 2^{k+3}D`, All `k : Nat`)

For any `k : Nat` (`CD R (k + 3)`, dimension `2^{k+3}`: `8D, 16D, 32D, 64D, ...`) and **any** nonzero reference `A` (even a top-dimensional zero divisor blinding `2ⁿ - 4n + 4` dimensions), generate its `2ᵏ` Walsh–Hadamard sign-flipped views `{O_s(A)}` (`s ∈ ObsSign k`). Setting `k = 0` recovers `S⁷` (`1` view) as the base case.

### 3.1 Exact Single-Step & Two-Sided Chain Sensitivity Conservation
Machine-checked in `hyperdim_noise_propagation_all` and `noise_chain_propagation_all`:

$$\sum_{s \in \text{ObsSign } k} \lVert O_s(A) \cdot X - O_s(A) \cdot X' \rVert^2 \;=\; 2^k \lVert A \rVert^2 \, \lVert X - X' \rVert^2,$$

$$\sum_{s_1, s_2} \lVert (O_{s_1}(L) g) O_{s_2}(R) - (O_{s_1}(L) g') O_{s_2}(R) \rVert^2 \;=\; \sum_{s_1, s_2} \lVert O_{s_1}(L) (g O_{s_2}(R)) - O_{s_1}(L) (g' O_{s_2}(R)) \rVert^2 \;=\; (2^k)^2 \lVert L \rVert^2 \lVert R \rVert^2 \lVert g - g' \rVert^2.$$

- Every perturbation `Δ = X - X'` or `g - g'` propagates with **exact** total squared length — both for single interactions and for two-sided chains under **both** parenthesizations, even when `L` and `R` are maximally blind zero divisors (`68.75%` blind in `64D`).
- **Channel orthogonality ⟺ `1/2` balance (`observers_orthogonal_iff_balanced`):** The `2ᵏ` sign-flipped views are mutually `90°` perpendicular if and only if every recursive split down to the `8D` blocks sits in exact `1/2` balance.
- **Sharp Hurwitz reversal (`two_observer_recovery_iff_hurwitz`):** Just `2` complementary sign-flipped views recover every state at level `n + 1` **if and only if `n ≤ 3`** (`16D` is the unique level where one sign flip `(A, A')` suffices).

### 3.2 The Exact Cost of Recoverability & Exponential Visibility Collapse
- **Universal rank lower bound (exponential blindness past `8D`):** In dimension $d = 2^n$ ($n \ge 4$), a single top-blind zero divisor has kernel dimension $2^n - 4n + 4$ (Biss–Christensen–Dugger–Isaksen 2009), leaving visible rank $\mathrm{rank}(L_A) = 4n - 4 = 4(\log_2 d - 1) = O(\log d)$ (`100%` at `8D` → `75%` at `16D` → `50%` at `32D` → `31.25%` at `64D` → `0%` asymptotically). By rank subadditivity, **no** linear/algebraic observer schedule can recover a $2^n$-dimensional state from top-blind references with fewer than $\lceil 2^n / (4n - 4) \rceil = \Omega(d / \log d)$ views.
- **Sufficiency (`readings_determine_int_state`):** For every nonzero integer reference `A`, the `2ᵏ = d / 8` sign-flipped readings together uniquely determine every integer state `X` — staying within a logarithmic factor $\frac{1}{2}(\log_2 d - 1)$ of the universal rank floor while forming an exact operator-valued tight frame.
- **Single-sided sharp worst-case necessity (`worst_case_every_sign_necessary`):** At every depth `k`, there exists a single nonzero integer reference `A` where each of the `2ᵏ` views uniquely sees a state invisible to all other `2ᵏ - 1` views — omitting any one loses information.
- **Two-sided necessity in `16D` (`every_sign_pair_necessary_16d`):** Any two-sided schedule fixed before choosing `L, R` requires all `4` sign pairs under either grouping.

### 3.3 The Any-Block Octonionic Fold-Back Decoder
Write `A` as `2ᵏ` octonionic blocks `(a_j)` indexed by `j ∈ ObsSign k`, with `E_j(a_j)` placing `a_j` in slot `j` (zero elsewhere) and Walsh–Hadamard weights `χ_s(j) ∈ {+1, -1}`. Three zero-axiom theorems fold all `2ᵏ` readings straight back onto **any** single `8D` octonion block:

1. **Hadamard Collapse (`hadamard_fold_observer_to_block`, `any_block_hadamard_collapse`):**
   $$\sum_{s} \chi_s(j)\, \big(O_s(A) \cdot X\big) \;=\; 2^k \big(E_j(a_j) \cdot X\big).$$
2. **Single-Block Alternativity Across All Dimensions (`embedBlock_alternativity_cancel`):**
   Even though `CD R (k + 3)` is **not** alternative for `k ≥ 1`, every single-block element `E_j(a)` obeys all four exact conjugate cancellations on every state `X ∈ CD R (k + 3)`:
   $$\overline{E_j(a)}\,(E_j(a)\, X) = \lVert a \rVert^2 X, \qquad (X\, E_j(a))\,\overline{E_j(a)} = \lVert a \rVert^2 X$$
   (proved by induction on `k` using *only* octonion alternativity at `k = 0`).
3. **Exact Linear Reconstruction (`any_block_folding_decoder`, `decode_any_block_exact`):**
   $$\overline{E_j(a_j)} \left(\sum_{s} \chi_s(j)\, Y_s\right) \;=\; \big(2^k \lVert a_j \rVert^2\big)\, X.$$
   Whenever `2ᵏ ‖a_j‖²` is invertible for **any** single octonion block `j`, the entire `2^{k+3}`-dimensional state `X` is recovered with `100%` exactness.

### 3.4 Representation Retention vs. Decoder Failure (`pathion_mod5_decoder_separation`)
In `32D` (`CD Int 5`), take the unbalanced zero divisor `A = (sedWitnessA, 2 · sedWitnessA)` (`‖A‖² = 10`):
- **Global conjugate-back decoder (`tower_state_recovery_all`):** returns `4 · 10 · Z = 40 Z`, which **vanishes identically `mod 5`** (`40 ≡ 0 mod 5`).
- **Any-Block Folding Decoder (`pathion_mod5_decoder_separation`):** returns **`4 Z`** on block `0` and **`16 Z`** on block `2` — both invertible `mod 5` (`4 ≡ -1`, `16 ≡ 1 mod 5`), recovering `100%` of `Z mod 5`.
- **True observability loss (`mod 2`):** all four sign-flipped views coincide modulo `2` (joint rank collapses from `32` to `16`), where no decoder can recover the lost half.

This separates three distinct failure modes cleanly: **single-view blindness** (`A · X = 0`, solved by complementary views), **decoder failure** (`40 Z ≡ 0 mod 5`, information still `100%` intact in the raw readings), and **true observability collapse** (`mod 2`, genuine rank loss).

### 3.5 Spatial vs. Temporal Folding
- **Spatial folding (Erasure-Resilient Channel Code):** At `16D`, a canonical zero-divisor pair `(A, A')` splits `16 = 8 ⊕ 4 ⊕ 4` (`rank 12` each, `8D` shared octonionic core). Losing an entire view still leaves `75%` (`12/16`) rather than `50%` (`8/16`).
- **Temporal folding (Space Through Time):** A single local apparatus cycling through the `2ᵏ` Hadamard sign flips over time folds an arbitrarily high-dimensional `2^{k+3}` state without losing norm or information (for a stationary or dynamically compensated state).

---

## 4. External Additive Channel Noise & Observer Limits ([`NoisyChannel.lean`](../IdentityGenerator/NoisyChannel.lean))

When each received reading is corrupted by an unknown external error vector `E_s`:

$$Y_s = O_s(A) \cdot X + E_s,$$

**22 zero-axiom Lean theorems** in [IdentityGenerator/NoisyChannel.lean](../IdentityGenerator/NoisyChannel.lean) establish the exact noisy-channel geometry and observer-verification limits of the `2ᵏ`-view folding code:

1. **Exact Signal/Noise Separation & Pythagorean Channel Energy (`raw_decode_noisy_decomp`, `decodeReadings_noisy`, `channel_signal_plus_noise_energy`):**
   Linear decoding separates signal and noise identically (`decodeReadings(Y) = X + decodeReadings(E)`), and whenever noise is orthogonal to signal on each view (`⟨O_s(A)X, E_s⟩ = 0`), received channel energy splits cleanly by Pythagoras:
   $$\sum_s \lVert O_s(A) X + E_s \rVert^2 = 2^k \lVert A \rVert^2 \lVert X \rVert^2 + \sum_s \lVert E_s \rVert^2.$$
2. **Exact Orthogonal Projection, Least-Squares / ML Optimality & Zero Energy Penalty (`channel_residual_orth_codeword`, `channel_noise_pythagorean_unscaled`, `decodeReadings_pythagorean_and_least_squares`):**
   The `(2ᵏ · 2^{k+3})`-dimensional received reading space splits into an exact orthogonal direct sum $\mathcal{R} = \mathcal{C} \oplus_\perp \mathcal{C}^\perp$ of the code space $\mathcal{C} = \{(O_s(A)\,v)_s\}$ and the rejected noise space $\mathcal{C}^\perp = \ker(\mathrm{decodeReadings})$. Setting $\hat{X} = \mathrm{decodeReadings}(Y)$ gives, for **every** candidate state $V$ (even when $A$ is a maximally blind zero divisor):
   $$\sum_s \lVert Y_s - O_s(A)\, V \rVert^2 \;=\; \sum_s \lVert Y_s - O_s(A)\, \hat{X} \rVert^2 \;+\; 2^k \lVert A \rVert^2 \lVert \hat{X} - V \rVert^2.$$
   Thus `decodeReadings` is the **unique Euclidean least-squares / maximum-likelihood orthogonal projector** onto $\mathcal{C}$. Because the coding rate $R_k = 1 / 2^k = 8 / d$ matches the exact $1 / 2^k$ (`3k` dB) isotropic noise projection onto $\mathcal{C}$, $R_k \times \text{Processing Gain}_k = 1$ (**`0 dB` wasted energy**).
3. **Zero Worst-Case Noise Amplification, Exact Sharpness & `1 / 2ᵏ` Orthogonal Averaging (`cdList_cauchy_schwarz_int`, `noisy_channel_stability_int`, `noisy_channel_per_view_bound_int`, `noisy_channel_stability_eq_iff_codeword_int`, `noisy_channel_orth_averaging`):**
   Even when `A` is a zero divisor and `E_s` is adversarial across all `2ᵏ` views,
   $$\left\lVert \sum_s \overline{O_s(A)}\, E_s \right\rVert^2 \le 2^k \lVert A \rVert^2 \sum_s \lVert E_s \rVert^2,$$
   with equality (`ratio = 1.0000`) **if and only if** the noise is a coherent codeword `(2ᵏ‖A‖²) • E_s = O_s(A) · Δ_raw`. Under a uniform per-view cap `‖E_s‖² ≤ N`, `2ᵏ` cancels completely (`‖X̂ - X‖² ≤ N / ‖A‖²`), while pairwise-orthogonal channel errors drop by a full factor of `2ᵏ` (`16D → 3 dB`, `32D → 6 dB`, `64D → 9 dB`).
4. **Complete Multi-Block Syndrome Characterization & The Irreducibility–Uncheckability Duality (`blockSyndrome_noiseless_eq_zero`, `blockSyndrome_noisy_eq_noise_only`, `blockSyndrome_detects_corruption_16d`, `observer_eq_hadamard_blocks`, `hadamard_involution`, `all_blockSyndromes_zero_iff_codeword`, `irreducibility_uncheckability_duality`, `redundant_view_catches_all_single_view_corruption`):**
   Comparing any two `8D` octonionic block decodings (`blockSyndrome j₁ j₂ Y = decodeAnyBlock j₁ Y - decodeAnyBlock j₂ Y`) cancels `X` identically. Whenever every `8D` block of `A` is invertible, all syndromes vanish on an error `E` **if and only if** `E` is itself a valid codeword (`∃ Δ, ∀ s, E_s = O_s(A) · Δ`) — zero false positives and zero undetected non-codeword corruptions. Consequently, for any single view $s^*$:
   > **A nonzero corruption supported solely on view $s^*$ escapes all cross-block syndromes if and only if view $s^*$ is strictly necessary for noiseless recovery ($\exists \Delta \neq 0$ with $O_{s^*}(A)\Delta \neq 0$ and $O_s(A)\Delta = 0$ for all $s \neq s^*$).**
   >
   > $$\text{Undetectable single-view corruptions on } s^* \;=\; O_{s^*}(A)\!\left(\bigcap_{s \neq s^*} \ker L_{O_s(A)}\right).$$

   Whenever the remaining views already see every distinction (such as any generic non-zero-divisor reference `A`), `redundant_view_catches_all_single_view_corruption` proves **100% of single-view corruptions trigger a nonzero syndrome**. Wherever an observer is genuinely irreducible (the sole witness to a distinction), corruption along that distinction is mathematically indistinguishable from the state itself changing.
5. **Constructive Error Budget, Level B Meaning & Level C Calibration (`error_budget_quad_bound_int`, `levelB_meaning_preservation`, `levelC_calibration_contraction`):**
   Complete constructive formalizations of the 4-source quadratic error budget (`‖e_m + e_q + e_c + e_r‖² ≤ 4(‖e_m‖² + ‖e_q‖² + ‖e_c‖² + ‖e_r‖²)`), Level B fibre/meaning preservation without `Classical.choice`, and `(1 - η)^t` Level C feedback calibration contraction.

*(Scope boundary: these laws establish the exact finite-dimensional algebraic geometry of single-symbol representation, zero-divisor folding, and observer verification at rate $R_k = 8/d$ with `0 dB` energy penalty. They complement — rather than replace — Shannon's asymptotic probabilistic channel-coding theorem at $N \to \infty$.)*

---

## 5. The Folding Boundary (`β_c = 2` Horizon Geometry at All `n ≥ 4`)

Why does single-view isometry break cleanly at `16D`, and how does the blind-spot manifold behave as dimension grows (`32D, 64D, ...`)?

- **Below `8D` (`n ≤ 3`):** Every unit reference acts isometrically (`L_A^T L_A = I`). There is zero folding, zero spectral dispersion, and no phase transition.
- **At `16D` (`n = 4`) and every higher doubling (`n ≥ 4`):**
  1. Decomposing any reference `A = r · 1 + s · ℓ + w` (`w ⊥ 1, ℓ`) separates the two fixed references into a flat floor: `L_A^T L_A = (r² + s²) I - L_w²`, and every eigenspace (including the blind kernel) stays quantized in irreducible `4D` (`S³`) quaternionic blocks (Biss–Christensen–Dugger–Isaksen 2009, Lemma 3.5 & §3).
  2. Anti-commutation `L_w L_ℓ + L_ℓ L_w = 0` forces `L_w` on the `+i`-eigenspace of `L_ℓ` to be a complex skew-symmetric matrix `M(w)` whose Pfaffian factors out the universal `4D` isometric core `span{1, ℓ, w, wℓ}`:
     $$\det(L_w^T L_w) = \lVert w \rVert^{16}\, |Q_n(w)|^8, \qquad \deg Q_n = 2^{n-2} - 2.$$
     At `8D`, `deg Q_3 = 0` (`Q_3 ≡ 1`, rigid). At `16D`, `deg Q_4 = 2`, and `Q_4(w) = ⟨w, w'⟩ + i ⟨w, L_ℓ w'⟩` — the complex inner product of the observer `w` with its complementary partner `w'`, vanishing iff `w` sits in exact `1/2` balance and `90°` perpendicularity with `w'`.
  3. At every generic `4D`-kernel zero divisor (`16D, 32D, 64D, ...`), the transverse perturbation space inside `span{1, ℓ}⊥` is strictly `2`-dimensional (`{B ∈ so(4) : B L_ℓ + L_ℓ B = 0}`), giving **exact universal codimension `2 + 2 = 4`** (`dim Z_4(CD_n) = 2ⁿ - 5`: `11` in `S¹⁵`, `27` in `S³¹`, `59` in `S⁶³`).
  4. Therefore, under the weakest-response horizon action `S_min(A) = log λ_min(L_A^T L_A)`, the condensation threshold onto the blind horizon stays locked at **`β_c = codim / 2 = 4 / 2 = 2`** (with Fisher divergence `g_{ββ} ~ (2 - β)⁻²`) at **every** dimension `16D, 32D, 64D, ...` — even while a typical single perspective plunges exponentially toward blindness (`E[λ_min]` drops `1.000 → 0.250 → 0.079 → 0.033` across `8D → 16D → 32D → 64D`).

---

## 6. Prior Art vs. New Contributions (Honest Boundary)

| Result | Status / Attribution |
|---|---|
| `L_A^T L_A = (r² + s²) I - L_w²`, `4`-multiplicity of eigenspaces/kernels, `16D` spectrum `1, 1 ± δ`, and max annihilator `2ⁿ - 4n + 4` | **Known prior art:** Moreno (1998); Biss, Christensen, Dugger & Isaksen (2009, `arXiv:0905.2987`). |
| **Two-reference doubling uniqueness past `8D`** (`two_reference_doubling_unique`, `cd_two_reference_consistent_all`) | **New — machine-checked in Lean 4, zero axioms** (`CayleyDickson.lean`). |
| **Tower-wide noiseless dimensional folding & perturbation propagation (`S¹ → S³ → S⁷ → 2^{k+3}D`)**: single-view exact propagation (`noise_exact_propagation_s1/s3/s7`, `noise_single_step_recovery_s3/s7`, `noise_swap_preserves_re_s3`, `noise_unit_edit_trace_s3`) and `2ᵏ`-view folded single-step & two-sided chain propagation (`hyperdim_noise_propagation_all`, `noise_chain_propagation_all`) | **New — machine-checked in Lean 4, zero axioms** (`HopfAndSedenions.lean`). |
| **`1/2`-Balance ⟺ Orthogonality, `2`-Observer `⟺ n ≤ 3`, & Sharp Worst-Case View Bounds** (`observers_orthogonal_iff_balanced`, `two_observer_recovery_iff_hurwitz`, `worst_case_every_sign_necessary`, `every_sign_pair_necessary_16d`) | **New — machine-checked in Lean 4, zero axioms** (`HopfAndSedenions.lean`). |
| **Any-Block Octonionic Fold-Back Decoder (`embedBlock_alternativity_cancel` — `8D` universal atomic core) & `32D mod 5` Decoder Separation** (`any_block_folding_decoder`, `decode_any_block_exact`, `pathion_mod5_decoder_separation`) | **New — machine-checked in Lean 4, zero axioms** (`HopfAndSedenions.lean`). |
| **Exact Orthogonal ML Noise Projection, Tightness, `1/2ᵏ` Averaging, Complete Syndrome Characterization & Irreducibility–Uncheckability Duality** (`channel_residual_orth_codeword`, `decodeReadings_pythagorean_and_least_squares`, `noisy_channel_stability_eq_iff_codeword_int`, `all_blockSyndromes_zero_iff_codeword`, `irreducibility_uncheckability_duality`, `redundant_view_catches_all_single_view_corruption`) | **New — machine-checked in Lean 4, 22/22 zero axioms** (`NoisyChannel.lean`). |
| **Complex Pfaffian partner identity `Q_4(w) = ⟨w, w'⟩ + i ⟨w, L_ℓ w'⟩` & universal codimension-`4` / `β_c = 2` horizon condensation across `16D, 32D, 64D`** | **New — derived & numerically verified** (`verify_folding.py` & `../important-theorems/scripts/phase_transition_probe.py`). |

---

## Run the Verification

```sh
# 1. Machine-check all algebraic theorems in Lean 4 (zero Mathlib, zero sorry, 213/213 CD+folding+channel theorems zero axioms)
cd .. && lake build && lake env lean Audit.lean && lake env lean FullAudit.lean

# 2. Run the standalone numerical verification (S³ 1M-step, S⁷ both groupings,
#    16D/32D/64D top-blind single-step & two-sided chain folding, 32D mod-5 separation,
#    universal codimension-4 horizon check, ML orthogonal projection, and Irreducibility-Uncheckability duality)
python3 verify_folding.py
```
