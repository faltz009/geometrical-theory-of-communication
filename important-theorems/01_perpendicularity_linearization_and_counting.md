# 01 · Perpendicularity, Linearization & Counting

## 1. Perpendicularity Is Definitional to Linearization
Take any closed, scale-invariant space — a circle `S¹` or any unit sphere `S^n` (`⟨r, r⟩ = 1`). Differentiate the unit-norm constraint at a fixed reference `r`:

$$\langle r, r \rangle = 1 \quad\Longrightarrow\quad \langle r, dr \rangle = 0.$$

The local linear approximation (tangent space) at `r` is **literally the `90°` orthogonal complement of the reference**:

$$T_r S^n = \{ v : \langle r, v \rangle = 0 \} = r^\perp.$$

On the unit circle `e^{is/R} = 1 + is/R - s²/(2R²) + O(s³/R²)`, the linear displacement `is` is perpendicular to the radius `1`, while curvature enters at second order `s²/(2R)` along the radial direction. Moving along the tangent leaves the local reference reading unchanged (`orthogonal_motion_leaves_count_unchanged` in `QuarterTurn.lean`).

## 2. Algebra & Geometry Are Inseparable — Why `2 ↔ 1/2` Is Fundamental
- **Linearization (`T_r S^n = r^⊥`) over "needing a plane to count":** Abstract Peano counting lives on a 1D line, so claiming *"counting requires a plane"* invites an immediate objection. The airtight mathematical statement is stronger and universally accepted: **linearization is perpendicularity** (`sphere_linearization_iff_perpendicular`, `tangent_uniquely_quarterTurn` in `QuarterTurn.lean`), and **algebra and geometry cannot be separated**. Locally flattening any closed scale-invariant space forces the orthogonal tangent `r^⊥`, and reading a coordinate without disturbing the reference relies on orthogonal motion (`orthogonal_motion_leaves_count_unchanged`).
- **Ratios of ratios (the square diagonal):** A unit square `(1, 1)` pairs two equal perpendicular readings where neither axis can be privileged. Its diagonal ratio satisfies `r² = 1² + 1² = 2` (`√2`), and normalizing onto the unit circle `S¹` lands at `(1 + i)/√2` (`45°`), where each orthogonal axis carries **exact `1/2` of the squared norm** (`\cos^2 45^\circ = 1/2`).
- **Why `2` is fundamental:** Binding a fixed reference `a` and its perpendicular change `b` into one closed object `(a, b)` doubles dimension (`× 2`) at every step (`1 → 2 → 4 → 8 → 16 → 2^n`), and exact symmetry between the two halves (`‖a‖² = ‖b‖²`) is `1/2`.

## 3. Rational vs. Irrational — Closure vs. Non-Closing Relational Return
Every number records a comparison against a reference:
- **Rational (`p/q`):** A relation whose reading closes in a finite loop (e.g. `1/7 = 0.142857...` has period 6 because `10^6 ≡ 1 (mod 7)`).
- **Irrational (`√2`, `π`, `e`):** The finite relation itself stays exact (`r² = 2`, half-turn arc `π`, unit growth `e`), while cutting a closed turn onto a linear decimal expansion never repeats (`Niven's theorem`: a rational turn `2π/q` has a rational cosine only for `q ∈ {1, 2, 3, 4, 6}`).
- **Machine consequence (`α = √2 - 1`):** Sampling an irrational ratio of two ideal oscillators with binary return symbols `b_n = ⌊(n+1)α⌋ - ⌊nα⌋` produces long-run frequency `→ α`. No fixed finite-state machine can reproduce the sequence forever, because finite states force periodic output (`p/q`); preserving the physical generating relation itself remains compact.

## 4. Three Independent Derivations of the `90°` Quarter-Turn (`k = 4`)
1. **Algebraic (`QuarterTurn.lean`):** Among cyclic operators satisfying distinction, non-collapsing composition, and exact opposition (`-1`), the admissible orders are the even integers `≥ 4`, with **`k = 4` (`J² = -I, J⁴ = I`)** as the unique minimum (`quarter_turn_unique_min_order`). `S⁰` collapses `(0, 0) = (1, 1)`; `C₃` can compute NAND with an arbitrary readout but lacks exact `-1`.
2. **Physical / Observational (Single Scalar Harmonic `x(θ) = cos θ`, step `δ`):** Pairing two readings `(x, y) = (cos θ, cos(θ + δ))` recovers the missing orthogonal component `sin θ = (x cos δ - y)/sin δ` whenever `sin δ ≠ 0`. Setting **`δ = 90°`** simultaneously maximizes:
   - **Phase-space area:** `π|\sin δ|` (collapses to `0` at `180°` — disagreement in sign ≠ independence of evidence),
   - **Worst-direction noise margin:** smallest singular value `\sqrt{1 - |\cos δ|}`,
   - **Binary distinguishability:** `4` equiprobable quadrants (`2` full bits from `2` signs; `180°` yields only `1` bit).
   *(Guardrail: binary sign optimality alone allows distorted curves like `cos³ θ`; Euclidean circular geometry requires metric/amplitude calibration.)*
3. **Space ↔ Time & Winding Number:** For a harmonic, `d/dθ cos θ = cos(θ + π/2)` (local derivative = distant `90°` measurement), and discrete `90°` stepping `x_{n+2} = 2 cos(π/2) x_{n+1} - x_n = -x_n` maps `(x_n, x_{n+1}) ↦ (x_{n+1}, -x_n)` — which is `-J` (equivalently, recording `(x_n, -x_{n+1})` or stepping backward maps `(a, b) ↦ (-b, a)`, literally `+J`). Bounded phase increments `< π` recover an integer winding number around closed paths (`π₁(S¹) = ℤ`), giving a topological route from continuous motion to discrete counts.

## 5. Curvature & Parallel Transport (`P J_p = J_q P`)
On a curved oriented surface (e.g. a sphere), parallel transport `P` around a closed loop rotates any tangent vector (holonomy — the mismatch measures curvature), so no global continuous "forward" arrow exists. **Yet `P` commutes everywhere with the positive `90°` turn `J`:**

$$P J_p = J_q P.$$

Because parallel transport sends any positively oriented orthonormal frame to another, the **operation** (`J`, turning `90°`) survives global curvature where every absolute direction fails — explaining geometrically why relational laws travel between observers while absolute state labels do not.

## 6. The Triadic Axis Recurrence (`1+1+1 = 3 → 3+1+3 = 7 → 7+1+7 = 15`)
Why does moving one step past the minimal `S¹` (`1 + 1`) loop jump immediately to **three** perpendicular axes plus one scalar accumulator (`3 + 1`, `S³`)?

Proved universally for every level `n : Nat` in `CayleyDickson.lean` (`cd_triad_doubling`, `cdImagDim_triad_recurrence`):
- Take any purely imaginary axis `x` (`cdIsImag x`, `cdRe x = 0`) and adjoin **one** new perpendicular unit `ℓ = (0, 1)`.
- Their interaction `k = x' · ℓ = (0, x)` is **forced** to anti-commute (`ℓ · x' = -k`), sit mutually perpendicular to `x'`, `ℓ`, and the scalar axis `1` (`x' ⊥ ℓ`, `x' ⊥ k`, `ℓ ⊥ k`, `1 ⊥ k`), preserve norm (`‖k‖² = ‖x‖²`), and stay purely imaginary so it feeds straight into the next rung.
- Therefore, the number of perpendicular (imaginary) axes satisfies the exact triadic recurrence:
  $$2^{n+1} - 1 \;=\; \underbrace{(2^n - 1)}_{\text{old axes}} \;+\; \underbrace{1}_{\text{new perpendicular }\ell} \;+\; \underbrace{(2^n - 1)}_{\text{their interaction } (\text{old}\cdot\ell)}.$$
- **At `S³` (`3 + 1`):** `1 + 1 + 1 = 3` (`i`, `j`, `ij = k`) — **the first triad** — plus `1` scalar accumulator (`w`). Two interacting things (`i`, `j`) plus their interaction (`ij`) automatically force `3` spatial dimensions: explaining why triadics (Peirce's triad, behaviorism's triple contingency) are structurally fundamental, why causal order (`ij = -ji`) needs a third axis to record sign, and making Poincaré–Bendixson (3D as the minimum unconstrained space where curves pass over loops into knots and chaos) a dynamical corollary of the triad rather than a separate postulate.
- **Up the tower:** `3 + 1 + 3 = 7` at `S⁷` (two triads bridged by `ℓ`, forming the 7 associative triads of the Fano plane — mirrored by `G2Stab_uvp_is_identity`, where fixing `(u, v)` + one perpendicular `p` fixes all of `𝕆`), and `7 + 1 + 7 = 15` at `S¹⁵`.

## Future Lean Targets
- Discrete harmonic quarter-turn recurrence `(x_n, x_{n+1}) ↦ (x_{n+1}, -x_n)` (`-J`) and `(x_n, -x_{n+1}) ↦ (-x_{n+1}, -x_n)` (`+J`) bridged directly to `J` in `QuarterTurn.lean`.
- Discrete winding-number theorem for step-bounded `S¹` paths (`< π` per step).
