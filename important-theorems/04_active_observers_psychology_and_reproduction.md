# 04 · Active Observers, Geometric Prediction Error & System Psychology

## 1. Geometric Prediction Error (FEP on `S¹` and `S³`)
For a system receiving sequential inputs `g₁, g₂, ..., g_t` on a compact Lie group (`S¹` or `S³ = SU(2)`) with bi-invariant metric `d` and identity element `𝕀`:
- **Running product:** `C_t = g₁ g₂ ⋯ g_t` (`C_t = C_{t-1} g_t` in `O(1)` per timestep).
- **Universal unlearned model:** the identity element `𝕀` itself (coherence).
- **Geometric prediction error:** `σ_t = d(C_t, 𝕀)` (on `S³`, `σ_t = \arccos(w_{C_t})`).
- **Two exact properties lacking in scalar KL divergence:**
  1. **Exact group-state perturbation propagation:** By bi-invariance of `d`, perturbing any `g_k` by `ε` shifts the **full group state `C_t` by exactly `ε`** (`d(C'_t, C_t) = ε`) regardless of sequence length or position; its scalar distance from identity satisfies the triangle inequality **`|d(C'_t, 𝕀) - d(C_t, 𝕀)| ≤ ε`** (with equality along geodesics through `𝕀`, whereas e.g. `e^{-iα}` and `e^{iα}` sit `2α` apart while sharing identical scalar error `α` — illustrating why keeping the full group element `C_t` retains directional information lost by any scalar readout).
  2. **Uniform sensitivity:** `‖∂C_t / ∂g_k‖ = 1` for every `k = 1, ..., t` (no blind spots).
- **Closure coupling vs. Kuramoto synchronization:** Kuramoto drives `n` oscillators onto a `1D` manifold of identical phases (*unison*); closure coupling (`∂σ/∂θ_k`) drives them onto the `(n - 1)`-dimensional manifold `\sum θ_k \equiv 0 \pmod{2\pi}` (*harmony*).
- **Criticality as necessity:** Away from criticality, a frozen system trivially holds `σ ≈ 0` with zero environmental information while a chaotic system never closes; `σ_t` has maximal dynamic range right at criticality.
- *Operational clinical mapping (running self-chain `C_t`):* ego dissolution (`C_t → 𝕀`, isotropic zero gradient), life review (chain re-indexing `g_k = C_{k-1}^{-1} C_k`), fragmentation (forked incompatible chains), therapeutic integration (recomposition into lower residual `σ`).

## 2. Active Observers, Embodied Confounding & the Useful Scale Window
When observation interacts with the world (`y_t = M(x_t, r_t)`, `a_t = π(r_t, y_t)`, `x_{t+1} = T(x_t, a_t, w_t)`, `r_{t+1} = F(r_t, y_t, a_t)`):
- **Compressed Markov criterion:** A compressed record `C(h)` supports an autonomous update `C(U_a(h)) = f_a(C(h))` iff `C(h) = C(h') ⇒ C(U_a(h)) = C(U_a(h'))` for all admissible actions `a`.
- **Active (bisimulation) identity:** Two states are actively equivalent iff every finite action sequence yields identical reading sequences (*looking again* ≠ *changing how you look*).
- **Embodied confounding (`dc/dt = ∂_t c + v · ∇c`):** Along `x = t`, `c₀ + x` (spatial slope `+1`) and `c₀ + 2t - x` (spatial slope `-1`) produce the identical infinite time series. Reversing heading (`v → -v`) or pairing complementary observers unconfounds them via exact `1/2` balance:
  $$\partial_t c = \frac{d_+ + d_-}{2}, \qquad v \cdot \nabla c = \frac{d_+ - d_-}{2}.$$
- **Useful scale window of an observer:** In a field with slope `g`, curvature bound `K`, comparison error `ε`, temporal drift `b`, speed `v`, and memory lifetime `τ`, a guaranteed distinction exists iff:
  $$g_{\mathrm{eff}} = g - \frac{b}{v} > 0, \qquad g_{\mathrm{eff}}^2 > 2 K \varepsilon, \qquad L \in \left[\frac{g_{\mathrm{eff}} - \sqrt{g_{\mathrm{eff}}^2 - 2K\varepsilon}}{K},\; \frac{g_{\mathrm{eff}} + \sqrt{g_{\mathrm{eff}}^2 - 2K\varepsilon}}{K}\right] \cap (0, v\tau].$$
  Scale belongs to the interaction, not to an isolated object.

## 3. Architectural Orthogonality, Avoidance Blindness & System Psychology
- **Protected measurement (The Trinity `S1 / S2 / S3`):** Orthogonality becomes access control: updating expectation `m` (`S3`) must leave raw sample `s` (`S1`) unaltered before mediation (`S2`):
  $$\mathrm{readSample}(U(s, m)) = s.$$
  Swapping comparison and overwrite in a 1-slot register, or letting expectation overwrite raw input, manufactures fake zero residual (`e = 0`) while blind.
- **Avoidance blindness:** Under a protective policy `a = 1`, *"danger persists and protection works"* and *"danger has disappeared"* both yield `harm = 0`. The protective action deletes the only observation (`a = 0`) that could distinguish the two worlds — proving that immediate surprise minimization (`e = 0`), information gain (`a = 0`), and viability (`V`) can diverge.
- **Hidden control (`e = d + u = 0 ⇒ d = e - u`):** A quiet observable residual `e = 0` can conceal massive active compensation `u = -d` against environmental forcing `d`. Recovering `d` requires observing both the residual and the compensating effort/environment together — the formal basis for System Psychology's critique of isolated individual diagnosis (DSM-5).
- *Operational definitions (not separate axioms):*
  - *Thinking* = internalized equivariance `C(T_a(x)) = \widehat{T}_a(C(x))` (evaluating actions internally before risking the body).
  - *Unconscious influence* = history compiled into the transition function `F` even when verbal recall is absent.
  - *Triple contingency* (`Antecedent → Behavior → Consequence`) = rotating roles of one closed loop (`observer = information`).
  - *Freedom* = the set of distinct outcomes an agent can intentionally reach while preserving viability `V` (decoupling the conditions that *formed* an identity from the conditions needed to *preserve* it).

## 4. Autocatalytic Lineages & Collective Blindness (Institutions & Science)
Three distinct capacities can come apart: *(1) keeping a result* ≠ *(2) keeping an operation* ≠ *(3) reproducing an observer capable of self-correction*.
- **Greatest fixed point of reproducible competence (`C_∞`):** Iterating `C_{n+1} = {r ∈ C_n : ∃ s ∈ C_n, r → s}` isolates lineages that can survive indefinitely. In a `4`-type faculty (`A → B → {C, D}`, `C → B`, `D → ∅`), all four pass today's exam `100%`, yet selecting `D` kills the lineage one generation later while results still look healthy.
- **Hereditary blindness theorem (`E_{t+1} = f_t ∘ E_t`):** Processing only prior archives can never refine equivalence classes (`rank(F E) ≤ rank(E)`). Ten thousand reviewers reading `u` alone (rank 1) achieve unanimous consensus on a false law `v = u` while completely blind to `u - v`; only an independent external interaction `N(x)` (`E_{t+1} = (E_t, N)`) restores observability.
- **Blueprint for Open Research Network:** Preserve `(claim, nearest live alternative, separating observation, provenance of each reading)` so redundant copies of `u` never masquerade as independent evidence.

## Future Lean Targets
- Axiom-free formalization in `RelationalLaws.lean` (or a companion module) of: active bisimulation equivalence, Markov compression test `C(U_a h) = f_a(C(h))`, hereditary blindness `E_{t+1} = f_t ∘ E_t`, and greatest fixed point `C_∞`.
