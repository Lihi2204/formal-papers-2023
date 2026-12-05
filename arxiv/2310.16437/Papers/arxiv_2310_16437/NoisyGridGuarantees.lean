module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent P. Grande, Michael T. Schaub,
   "Non-isotropic Persistent Homology: Leveraging the Metric Dependency of PH",
   arXiv:2310.16437v1, https://arxiv.org/abs/2310.16437v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16437.GridGeometry

/-!
# Theoretical Guarantees for Noisy Orthogonal Grids (Theorem A.1)

This module formalizes Theorem A.1 from Appendix A of *Non-isotropic
Persistent Homology: Leveraging the Metric Dependency of PH* (`arXiv:2310.16437v1`), together with
a compiling counterexample showing that the strict noise bound $2\delta < d_1$ (omitted in the
source statement) is required, and a concrete non-vacuity instantiation with nonzero noise at an
oblique probing angle.

## Main declarations

- `Papers.arxiv_2310_16437.noisyGrid`, `Papers.arxiv_2310_16437.noisyGridDist`,
  `Papers.arxiv_2310_16437.scaledNoisyGridDist`: additively perturbed rotated $n_1 \times n_2$
  grid and its unscaled / directionally scaled pairwise distances.
- `Papers.arxiv_2310_16437.noisyGrid_shiftIntervalMass`: Theorem A.1—under $n_1, n_2 \ge 2$,
  $0 < d_1 < d_2$, $2\delta < d_1$, $1 \le s \le (d_2 - 2\delta)/(d_1 + 2\delta)$, and
  $\|\varepsilon(p)\| < \delta$ for all $p$, every optimal quadratic bistochastic transport plan
  maps all $(n_1 - 1)n_2$ intra-row classes to multiplicative shifts inside
  $[(s_1 d_1 - 2s\delta)/(d_1 + 2\delta), (s_1 d_1 + 2s\delta)/(d_1 - 2\delta)]$, giving
  unweighted interval mass at least $(n_1 - 1)n_2$.
- `Papers.arxiv_2310_16437.noisyGrid_largeNoise_counterexample`: counterexample showing that
  dropping $2\delta < d_1$ allows the claimed interval to become empty even under every stated
  hypothesis of Theorem A.1.
- `Papers.arxiv_2310_16437.noisyGrid_nonvacuous_example`: concrete joint-satisfiability
  instantiation of Theorem A.1 on a $2 \times 2$ grid with nonzero perturbation at $\psi = \pi/4$.

## Source correspondence

- Appendix A: `noisyGrid`, `noisyGridDist`, `scaledNoisyGridDist`,
  `noisyGrid_shiftIntervalMass`.

## Formalization Notes

See `README.md#formalization-notes`: Theorem A.1 omits the
lower bound $2\delta < d_1$ needed to keep the upper-endpoint denominator $d_1 - 2\delta$ positive
(`noisyGrid_largeNoise_counterexample`), omits the implicit lower bound $s \ge 1$, and states an
exact interval mass $(n_1 - 1)n_2$ whereas inter-row shifts can also fall in the interval (e.g.
when $s = 1$), so the valid general conclusion is mass at least $(n_1 - 1)n_2$.
-/

public section

namespace Papers.arxiv_2310_16437

open scoped InnerProductSpace RealInnerProductSpace
open SimpleGraph

/-! ### Noisy Grid Point Cloud and Distance Perturbation Bounds -/

section NoisyGridGeometry

/-- Additively perturbed rotated $n_1 \times n_2$ orthogonal grid:
$P_\varepsilon(p) = P(p) + \varepsilon(p)$. -/
@[expose] noncomputable def noisyGrid (n₁ n₂ : ℕ) (φ d₁ d₂ : ℝ)
    (ε : Fin n₁ × Fin n₂ → EuclideanSpace ℝ (Fin 2)) (p : Fin n₁ × Fin n₂) :
    EuclideanSpace ℝ (Fin 2) :=
  rotatedGrid n₁ n₂ φ d₁ d₂ p + ε p

/-- Unscaled Euclidean distance on the noisy rotated grid. -/
@[expose] noncomputable def noisyGridDist (n₁ n₂ : ℕ) (φ d₁ d₂ : ℝ)
    (ε : Fin n₁ × Fin n₂ → EuclideanSpace ℝ (Fin 2)) (p q : Fin n₁ × Fin n₂) : ℝ :=
  dist (noisyGrid n₁ n₂ φ d₁ d₂ ε p) (noisyGrid n₁ n₂ φ d₁ d₂ ε q)

/-- Directionally scaled distance $d_{\mathbf{u}(\psi), s}$ on the noisy rotated grid. -/
@[expose] noncomputable def scaledNoisyGridDist (n₁ n₂ : ℕ) (φ d₁ d₂ ψ s : ℝ)
    (ε : Fin n₁ × Fin n₂ → EuclideanSpace ℝ (Fin 2)) (p q : Fin n₁ × Fin n₂) : ℝ :=
  dirDist (unitDir ψ) s (noisyGrid n₁ n₂ φ d₁ d₂ ε p) (noisyGrid n₁ n₂ φ d₁ d₂ ε q)

/-- Definitional formula for `noisyGrid`. -/
theorem noisyGrid_def (n₁ n₂ : ℕ) (φ d₁ d₂ : ℝ)
    (ε : Fin n₁ × Fin n₂ → EuclideanSpace ℝ (Fin 2)) (p : Fin n₁ × Fin n₂) :
    noisyGrid n₁ n₂ φ d₁ d₂ ε p = rotatedGrid n₁ n₂ φ d₁ d₂ p + ε p := rfl

/-- Definitional formula for `noisyGridDist`. -/
theorem noisyGridDist_def (n₁ n₂ : ℕ) (φ d₁ d₂ : ℝ)
    (ε : Fin n₁ × Fin n₂ → EuclideanSpace ℝ (Fin 2)) (p q : Fin n₁ × Fin n₂) :
    noisyGridDist n₁ n₂ φ d₁ d₂ ε p q =
      dist (noisyGrid n₁ n₂ φ d₁ d₂ ε p) (noisyGrid n₁ n₂ φ d₁ d₂ ε q) := rfl

/-- Definitional formula for `scaledNoisyGridDist`. -/
theorem scaledNoisyGridDist_def (n₁ n₂ : ℕ) (φ d₁ d₂ ψ s : ℝ)
    (ε : Fin n₁ × Fin n₂ → EuclideanSpace ℝ (Fin 2)) (p q : Fin n₁ × Fin n₂) :
    scaledNoisyGridDist n₁ n₂ φ d₁ d₂ ψ s ε p q =
      dirDist (unitDir ψ) s (noisyGrid n₁ n₂ φ d₁ d₂ ε p) (noisyGrid n₁ n₂ φ d₁ d₂ ε q) := rfl

/-- Symmetry of `noisyGridDist`. -/
theorem noisyGridDist_symm (n₁ n₂ : ℕ) (φ d₁ d₂ : ℝ)
    (ε : Fin n₁ × Fin n₂ → EuclideanSpace ℝ (Fin 2)) (p q : Fin n₁ × Fin n₂) :
    noisyGridDist n₁ n₂ φ d₁ d₂ ε p q = noisyGridDist n₁ n₂ φ d₁ d₂ ε q p :=
  dist_comm _ _

/-- Symmetry of `scaledNoisyGridDist`. -/
theorem scaledNoisyGridDist_symm (n₁ n₂ : ℕ) (φ d₁ d₂ ψ s : ℝ)
    (ε : Fin n₁ × Fin n₂ → EuclideanSpace ℝ (Fin 2)) (p q : Fin n₁ × Fin n₂) :
    scaledNoisyGridDist n₁ n₂ φ d₁ d₂ ψ s ε p q =
      scaledNoisyGridDist n₁ n₂ φ d₁ d₂ ψ s ε q p :=
  dist_comm _ _

private lemma noisyGrid_sub (n₁ n₂ : ℕ) (φ d₁ d₂ : ℝ)
    (ε : Fin n₁ × Fin n₂ → EuclideanSpace ℝ (Fin 2)) (p q : Fin n₁ × Fin n₂) :
    noisyGrid n₁ n₂ φ d₁ d₂ ε p - noisyGrid n₁ n₂ φ d₁ d₂ ε q =
      (rotatedGrid n₁ n₂ φ d₁ d₂ p - rotatedGrid n₁ n₂ φ d₁ d₂ q) + (ε p - ε q) := by
  rw [noisyGrid_def, noisyGrid_def]
  abel

private lemma norm_noise_sub_lt {n₁ n₂ : ℕ} {δ : ℝ}
    {ε : Fin n₁ × Fin n₂ → EuclideanSpace ℝ (Fin 2)} (hε : ∀ p, ‖ε p‖ < δ)
    (p q : Fin n₁ × Fin n₂) :
    ‖ε p - ε q‖ < 2 * δ := by
  have htri : ‖ε p - ε q‖ ≤ ‖ε p‖ + ‖ε q‖ := norm_sub_le (ε p) (ε q)
  linarith [hε p, hε q]

private lemma norm_dirScale_noise_sub_lt {n₁ n₂ : ℕ} {ψ s δ : ℝ} (hs1 : 1 ≤ s)
    {ε : Fin n₁ × Fin n₂ → EuclideanSpace ℝ (Fin 2)} (hε : ∀ p, ‖ε p‖ < δ)
    (p q : Fin n₁ × Fin n₂) :
    ‖dirScale (unitDir ψ) s (ε p - ε q)‖ < 2 * s * δ := by
  have hs0 : 0 < s := by linarith
  have hle : ‖dirScale (unitDir ψ) s (ε p - ε q)‖ ≤ s * ‖ε p - ε q‖ :=
    norm_dirScale_le (norm_unitDir ψ) hs1 (ε p - ε q)
  have hlt : ‖ε p - ε q‖ < 2 * δ := norm_noise_sub_lt hε p q
  nlinarith

/-- Unscaled distance perturbation bounds on the noisy grid:
$|d(P_\varepsilon(p), P_\varepsilon(q)) - d(P(p), P(q))| < 2\delta$. -/
theorem abs_noisyGridDist_sub_gridDist_lt {n₁ n₂ : ℕ} {φ d₁ d₂ δ : ℝ}
    {ε : Fin n₁ × Fin n₂ → EuclideanSpace ℝ (Fin 2)} (hε : ∀ p, ‖ε p‖ < δ)
    (p q : Fin n₁ × Fin n₂) :
    |noisyGridDist n₁ n₂ φ d₁ d₂ ε p q - gridDist n₁ n₂ φ d₁ d₂ p q| < 2 * δ := by
  rw [noisyGridDist_def, gridDist_def, dist_eq_norm, dist_eq_norm, noisyGrid_sub]
  have htri := abs_norm_sub_norm_le
    ((rotatedGrid n₁ n₂ φ d₁ d₂ p - rotatedGrid n₁ n₂ φ d₁ d₂ q) + (ε p - ε q))
    (rotatedGrid n₁ n₂ φ d₁ d₂ p - rotatedGrid n₁ n₂ φ d₁ d₂ q)
  rw [add_sub_cancel_left] at htri
  exact lt_of_le_of_lt htri (norm_noise_sub_lt hε p q)

/-- Scaled distance perturbation bounds on the noisy grid for $1 \le s$:
$|d_{\mathbf{u}(\psi), s}(P_\varepsilon(p), P_\varepsilon(q)) -
d_{\mathbf{u}(\psi), s}(P(p), P(q))| < 2s\delta$. -/
theorem abs_scaledNoisyGridDist_sub_scaledGridDist_lt {n₁ n₂ : ℕ} {φ d₁ d₂ ψ s δ : ℝ}
    (hs1 : 1 ≤ s) {ε : Fin n₁ × Fin n₂ → EuclideanSpace ℝ (Fin 2)} (hε : ∀ p, ‖ε p‖ < δ)
    (p q : Fin n₁ × Fin n₂) :
    |scaledNoisyGridDist n₁ n₂ φ d₁ d₂ ψ s ε p q - scaledGridDist n₁ n₂ φ d₁ d₂ ψ s p q| <
      2 * s * δ := by
  rw [scaledNoisyGridDist_def, scaledGridDist_def, dirDist_eq_norm_sub, dirDist_eq_norm_sub,
    noisyGrid_sub, map_add]
  have htri := abs_norm_sub_norm_le
    (dirScale (unitDir ψ) s (rotatedGrid n₁ n₂ φ d₁ d₂ p - rotatedGrid n₁ n₂ φ d₁ d₂ q) +
      dirScale (unitDir ψ) s (ε p - ε q))
    (dirScale (unitDir ψ) s (rotatedGrid n₁ n₂ φ d₁ d₂ p - rotatedGrid n₁ n₂ φ d₁ d₂ q))
  rw [add_sub_cancel_left] at htri
  exact lt_of_le_of_lt htri (norm_dirScale_noise_sub_lt hs1 hε p q)

end NoisyGridGeometry

/-! ### Spectral Band Separation and Theorem A.1 -/

section NoisyGridTheorem

private lemma spectrum_band_of_grid_gap {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    {d : (Fin n₁ × Fin n₂) → (Fin n₁ × Fin n₂) → ℝ}
    (hd_symm : ∀ p q, d p q = d q p)
    (hd_nn : ∀ p q, 0 ≤ d p q)
    (hd_pos : ∀ p q, p ≠ q → 0 < d p q)
    {lo hi mid : ℝ} (hhi_mid : hi ≤ mid)
    (hlo : ∀ p q : Fin n₁ × Fin n₂, p ≠ q → lo < d p q)
    (hhi : ∀ (i : Fin n₁) (hi' : i.1 + 1 < n₁) (j : Fin n₂),
      d (i, j) (⟨i.1 + 1, hi'⟩, j) < hi)
    (hmid : ∀ p q : Fin n₁ × Fin n₂, p.2 ≠ q.2 → mid < d p q)
    {spec : Fin (Fintype.card (Fin n₁ × Fin n₂) - 1) → ℝ}
    (hspec : IsZeroDeathSpectrum d spec) :
    (∀ j, 0 < spec j ∧ lo < spec j) ∧
      (∀ j, j.1 < (n₁ - 1) * n₂ → spec j < hi) ∧
      (∀ j, (n₁ - 1) * n₂ ≤ j.1 → mid < spec j) := by
  classical
  let m := Fintype.card (Fin n₁ × Fin n₂) - 1
  let k₁ := (n₁ - 1) * n₂
  have hsplit : k₁ + (n₂ - 1) = m := grid_index_split hn₁ hn₂
  have hcard_prod : Fintype.card (Fin n₁ × Fin n₂) = n₁ * n₂ := by simp
  have hcard_pos : 1 ≤ Fintype.card (Fin n₁ × Fin n₂) := by rw [hcard_prod]; nlinarith
  have hm_succ : m + 1 = Fintype.card (Fin n₁ × Fin n₂) := by omega
  have hpos_all : ∀ j : Fin m, 0 < spec j := hspec.pos hd_pos
  have hlo_all : ∀ j : Fin m, lo < spec j := by
    intro j
    by_cases hlo_pos : 0 < lo
    · have hbot : vrThresholdGraph d lo = ⊥ := by
        ext p q
        simp only [vrThresholdGraph_adj_iff, bot_adj, iff_false, not_and]
        intro hne hle _
        linarith [hlo p q hne]
      have hbetti : vrBettiZero d lo = Fintype.card (Fin n₁ × Fin n₂) := by
        rw [vrBettiZero_def, hbot, ← Nat.card_eq_fintype_card]
        let f : (Fin n₁ × Fin n₂) → (⊥ : SimpleGraph (Fin n₁ × Fin n₂)).ConnectedComponent :=
          fun x ↦ (⊥ : SimpleGraph (Fin n₁ × Fin n₂)).connectedComponentMk x
        have hbij : Function.Bijective f :=
          ⟨fun _ _ h ↦ reachable_bot.mp (ConnectedComponent.eq.mp h), fun c ↦ c.exists_rep⟩
        exact Nat.card_congr (Equiv.ofBijective f hbij).symm
      have hsp : vrBettiZero d lo =
          1 + (Finset.univ.filter fun l : Fin m ↦ lo < spec l).card := hspec.2.2 lo hlo_pos.le
      rw [hbetti] at hsp
      have hcard_eq : (Finset.univ.filter fun l : Fin m ↦ lo < spec l).card =
          Fintype.card (Fin m) := by
        rw [Fintype.card_fin]; omega
      have huniv := Finset.eq_univ_of_card _ hcard_eq
      have hmem : j ∈ Finset.univ.filter fun l : Fin m ↦ lo < spec l := by
        rw [huniv]; exact Finset.mem_univ j
      exact (Finset.mem_filter.mp hmem).2
    · push Not at hlo_pos
      exact lt_of_le_of_lt hlo_pos (hpos_all j)
  let E : Finset (Fin n₁ × Fin n₂) := Finset.univ.filter fun p ↦ p.1.1 + 1 < n₁
  have hE_ne : E.Nonempty := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (0 : ℕ) + 1 < n₁ by omega⟩⟩
  let edgeLen : Fin n₁ × Fin n₂ → ℝ :=
    fun p ↦ if h : p.1.1 + 1 < n₁ then d p (⟨p.1.1 + 1, h⟩, p.2) else 0
  obtain ⟨p₀, hp₀E, hp₀max⟩ := Finset.exists_max_image E edgeLen hE_ne
  let a_max := edgeLen p₀
  have hp₀_lt : p₀.1.1 + 1 < n₁ := (Finset.mem_filter.mp hp₀E).2
  have ha_max_eq : a_max = d p₀ (⟨p₀.1.1 + 1, hp₀_lt⟩, p₀.2) := by
    dsimp only [a_max, edgeLen]; simp only [hp₀_lt, ↓reduceDIte]
  have ha_max_nn : 0 ≤ a_max := by rw [ha_max_eq]; exact hd_nn _ _
  have ha_max_lt : a_max < hi := by
    rw [ha_max_eq]; exact hhi p₀.1 hp₀_lt p₀.2
  have hhoriz_amax : ∀ (i : Fin n₁) (hi' : i.1 + 1 < n₁) (j : Fin n₂),
      d (i, j) (⟨i.1 + 1, hi'⟩, j) ≤ a_max := by
    intro i hi' j
    have hmem : (i, j) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩
    have hle := hp₀max (i, j) hmem
    dsimp only [edgeLen] at hle
    simpa only [hi', ↓reduceDIte] using hle
  have hhead : ∀ j : Fin m, j.1 < k₁ → spec j < hi := by
    intro j hj
    have hbetti : vrBettiZero d a_max = n₂ :=
      vrBettiZero_eq_rows (by omega) hd_symm hhoriz_amax
        (fun p q hrow ↦ lt_trans ha_max_lt (lt_of_le_of_lt hhi_mid (hmid p q hrow)))
    have hsp : vrBettiZero d a_max =
        1 + (Finset.univ.filter fun l : Fin m ↦ a_max < spec l).card :=
      hspec.2.2 a_max ha_max_nn
    rw [hbetti] at hsp
    have hle_amax : spec j ≤ a_max := by
      by_contra hgt
      push Not at hgt
      have hsub : Finset.Ici j ⊆ Finset.univ.filter fun l : Fin m ↦ a_max < spec l := by
        intro l hl
        rw [Finset.mem_Ici] at hl
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, lt_of_lt_of_le hgt (hspec.2.1 hl)⟩
      have hcard_ge : m - j.1 ≤ (Finset.univ.filter fun l : Fin m ↦ a_max < spec l).card := by
        calc m - j.1 = (Finset.Ici j).card := (Fin.card_Ici j).symm
          _ ≤ _ := Finset.card_le_card hsub
      omega
    exact lt_of_le_of_lt hle_amax ha_max_lt
  have htail : ∀ j : Fin m, k₁ ≤ j.1 → mid < spec j := by
    intro j hj
    have hmid_nn : 0 ≤ mid := ha_max_nn.trans (ha_max_lt.le.trans hhi_mid)
    have hbetti : vrBettiZero d mid = n₂ :=
      vrBettiZero_eq_rows (by omega) hd_symm
        (fun i hi' j' ↦ ((hhi i hi' j').le).trans hhi_mid) hmid
    have hsp : vrBettiZero d mid =
        1 + (Finset.univ.filter fun l : Fin m ↦ mid < spec l).card :=
      hspec.2.2 mid hmid_nn
    rw [hbetti] at hsp
    by_contra hle
    push Not at hle
    have hsub : (Finset.univ.filter fun l : Fin m ↦ mid < spec l) ⊆ Finset.Ioi j := by
      intro l hl
      rw [Finset.mem_filter] at hl
      rw [Finset.mem_Ioi]
      by_contra hlj
      push Not at hlj
      linarith [hspec.2.1 hlj, hl.2]
    have hcard_le : (Finset.univ.filter fun l : Fin m ↦ mid < spec l).card ≤ m - 1 - j.1 := by
      calc _ ≤ (Finset.Ioi j).card := Finset.card_le_card hsub
        _ = m - 1 - j.1 := Fin.card_Ioi j
    omega
  exact ⟨fun j ↦ ⟨hpos_all j, hlo_all j⟩, hhead, htail⟩

/-- **Multiplicative shift concentration on noisy orthogonal grids**: on an $n_1 \times n_2$
orthogonal grid ($n_1, n_2 \ge 2$, $0 < d_1 < d_2$) perturbed by additive noise
$\|\varepsilon(p)\| < \delta$ with $2\delta < d_1$, for every probing direction $\psi$, every
scaling factor $1 \le s \le (d_2 - 2\delta)/(d_1 + 2\delta)$, and every optimal quadratic
bistochastic transport plan $T$ between the $0$-dimensional VR death spectra of the unscaled and
scaled noisy grids, every intra-row class $i < (n_1 - 1)n_2$ has multiplicative death shift inside
$$I := \left[\frac{s_1 d_1 - 2s\delta}{d_1 + 2\delta},\,
  \frac{s_1 d_1 + 2s\delta}{d_1 - 2\delta}\right],$$
and consequently the unweighted multiplicative shift diagram has mass at least $(n_1 - 1)n_2$ in
$I$. -/
theorem noisyGrid_shiftIntervalMass {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (φ ψ : ℝ) {d₁ d₂ s δ : ℝ} (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂)
    (hnoise : 2 * δ < d₁) (hs1 : 1 ≤ s) (hs : s ≤ (d₂ - 2 * δ) / (d₁ + 2 * δ))
    {ε : Fin n₁ × Fin n₂ → EuclideanSpace ℝ (Fin 2)} (hε : ∀ p, ‖ε p‖ < δ)
    {spec spec' : Fin (Fintype.card (Fin n₁ × Fin n₂) - 1) → ℝ}
    (hspec : IsZeroDeathSpectrum (noisyGridDist n₁ n₂ φ d₁ d₂ ε) spec)
    (hspec' : IsZeroDeathSpectrum (scaledNoisyGridDist n₁ n₂ φ d₁ d₂ ψ s ε) spec')
    {T : Fin (Fintype.card (Fin n₁ × Fin n₂) - 1) →
      Fin (Fintype.card (Fin n₁ × Fin n₂) - 1) → ℝ}
    (hT : IsOptimalBistochasticPlan spec spec' T) :
    let ms := multDeathShift T spec spec'
    let I := Set.Icc
      ((gridShift1 s ψ φ * d₁ - 2 * s * δ) / (d₁ + 2 * δ))
      ((gridShift1 s ψ φ * d₁ + 2 * s * δ) / (d₁ - 2 * δ))
    (∀ i, i.1 < (n₁ - 1) * n₂ → ms i ∈ I) ∧
      (n₁ - 1) * n₂ ≤ unweightedShiftIntervalMass ms I := by
  classical
  have hs0 : 0 < s := by linarith
  have hd₂ : 0 < d₂ := hd₁.trans hd₁₂
  have hδ_pos : 0 < δ := lt_of_le_of_lt (norm_nonneg _) (hε (⟨0, by omega⟩, ⟨0, by omega⟩))
  have hd1_add_pos : 0 < d₁ + 2 * δ := by linarith
  have hd1_sub_pos : 0 < d₁ - 2 * δ := by linarith
  have hs_mul : s * (d₁ + 2 * δ) ≤ d₂ - 2 * δ := (le_div_iff₀ hd1_add_pos).mp hs
  have hsep : d₁ + 2 * δ ≤ d₂ - 2 * δ := by nlinarith
  have hs1_le_s : gridShift1 s ψ φ ≤ s := (gridShift1_bounds hs1 ψ φ).2
  have hs1_pos : 0 < gridShift1 s ψ φ := gridShift1_pos hs0 ψ φ
  have hscaled_sep : gridShift1 s ψ φ * d₁ + 2 * s * δ ≤ d₂ - 2 * δ := by nlinarith
  let m := Fintype.card (Fin n₁ × Fin n₂) - 1
  let k₁ := (n₁ - 1) * n₂
  have hsplit : k₁ + (n₂ - 1) = m := grid_index_split hn₁ hn₂
  have hk1_pos : 0 < k₁ := Nat.mul_pos (by omega) (by omega)
  have hk1_lt : k₁ < m := by omega
  have hnoisy_lo : ∀ p q : Fin n₁ × Fin n₂, p ≠ q →
      d₁ - 2 * δ < noisyGridDist n₁ n₂ φ d₁ d₂ ε p q := by
    intro p q hne
    have hge := gridDist_distinct_ge (φ := φ) hd₁ hd₁₂.le hne
    have hpert := (abs_lt.mp (abs_noisyGridDist_sub_gridDist_lt (φ := φ) (d₁ := d₁) (d₂ := d₂)
      hε p q)).1
    linarith
  have hband := spectrum_band_of_grid_gap hn₁ hn₂ (noisyGridDist_symm n₁ n₂ φ d₁ d₂ ε)
    (fun _ _ ↦ dist_nonneg)
    (fun p q hne ↦ lt_trans hd1_sub_pos (hnoisy_lo p q hne))
    (lo := d₁ - 2 * δ) (hi := d₁ + 2 * δ) (mid := d₂ - 2 * δ)
    hsep hnoisy_lo
    (fun i hi j ↦ by
      have heq := gridDist_horiz_eq (φ := φ) (d₂ := d₂) hd₁ i hi j
      have hpert := (abs_lt.mp (abs_noisyGridDist_sub_gridDist_lt (φ := φ) (d₁ := d₁) (d₂ := d₂)
        hε (i, j) (⟨i.1 + 1, hi⟩, j))).2
      linarith)
    (fun p q hrow ↦ by
      have hge := gridDist_interRow_ge (φ := φ) (d₁ := d₁) hd₂ hrow
      have hpert := (abs_lt.mp (abs_noisyGridDist_sub_gridDist_lt (φ := φ) (d₁ := d₁) (d₂ := d₂)
        hε p q)).1
      linarith)
    hspec
  have hscaled_inter : ∀ p q : Fin n₁ × Fin n₂, p.2 ≠ q.2 →
      gridShift1 s ψ φ * d₁ + 2 * s * δ < scaledNoisyGridDist n₁ n₂ φ d₁ d₂ ψ s ε p q := by
    intro p q hrow
    have hdual := norm_dirScale_interRow_ge (n₁ := n₁) (n₂ := n₂) (φ := φ) (d₁ := d₁) (ψ := ψ)
      hd₂ hs0 hrow (ε p - ε q)
    have hdist_eq : scaledNoisyGridDist n₁ n₂ φ d₁ d₂ ψ s ε p q =
        ‖dirScale (unitDir ψ) s
          (rotatedGrid n₁ n₂ φ d₁ d₂ p - rotatedGrid n₁ n₂ φ d₁ d₂ q + (ε p - ε q))‖ := by
      rw [scaledNoisyGridDist_def, dirDist_eq_norm_sub, noisyGrid_sub]
    rw [← hdist_eq] at hdual
    have hw_lt : ‖ε p - ε q‖ < 2 * δ := norm_noise_sub_lt hε p q
    have hdiv_ge : 1 ≤ s / gridShift1 s ψ φ := (one_le_div hs1_pos).mpr hs1_le_s
    have hratio_pos : 0 < s / gridShift1 s ψ φ := div_pos hs0 hs1_pos
    have h1 : (s / gridShift1 s ψ φ) * (d₂ - 2 * δ) < (s / gridShift1 s ψ φ) * (d₂ - ‖ε p - ε q‖) :=
      mul_lt_mul_of_pos_left (by linarith) hratio_pos
    have h2 : d₂ - 2 * δ ≤ (s / gridShift1 s ψ φ) * (d₂ - 2 * δ) := by
      have hd2_pos : 0 < d₂ - 2 * δ := by linarith
      nlinarith
    linarith
  have hband' := spectrum_band_of_grid_gap hn₁ hn₂ (scaledNoisyGridDist_symm n₁ n₂ φ d₁ d₂ ψ s ε)
    (fun _ _ ↦ dist_nonneg)
    (fun p q hne ↦ by
      have hge := norm_le_norm_dirScale (norm_unitDir ψ) hs1
        (noisyGrid n₁ n₂ φ d₁ d₂ ε p - noisyGrid n₁ n₂ φ d₁ d₂ ε q)
      rw [← dirDist_eq_norm_sub, ← scaledNoisyGridDist_def, ← dist_eq_norm,
        ← noisyGridDist_def] at hge
      exact lt_of_lt_of_le (lt_trans hd1_sub_pos (hnoisy_lo p q hne)) hge)
    (lo := gridShift1 s ψ φ * d₁ - 2 * s * δ)
    (hi := gridShift1 s ψ φ * d₁ + 2 * s * δ)
    (mid := gridShift1 s ψ φ * d₁ + 2 * s * δ)
    le_rfl
    (fun p q hne ↦ by
      by_cases hrow : p.2 = q.2
      · have hge := scaledGridDist_sameRow_distinct_ge (φ := φ) (d₂ := d₂) (ψ := ψ) hd₁ hs0 hne hrow
        have hpert := (abs_lt.mp (abs_scaledNoisyGridDist_sub_scaledGridDist_lt (φ := φ) (d₁ := d₁)
          (d₂ := d₂) (ψ := ψ) hs1 hε p q)).1
        linarith
      · have hgt := hscaled_inter p q hrow
        nlinarith)
    (fun i hi j ↦ by
      have heq := scaledGridDist_horiz_eq (φ := φ) (d₂ := d₂) (ψ := ψ) hd₁ hs0 i hi j
      have hpert := (abs_lt.mp (abs_scaledNoisyGridDist_sub_scaledGridDist_lt (φ := φ) (d₁ := d₁)
        (d₂ := d₂) (ψ := ψ) hs1 hε (i, j) (⟨i.1 + 1, hi⟩, j))).2
      linarith)
    hscaled_inter hspec'
  have ha_gap : spec ⟨k₁ - 1, by omega⟩ < spec ⟨k₁, hk1_lt⟩ := by
    have h1 := hband.2.1 ⟨k₁ - 1, by omega⟩ (by dsimp only; omega)
    have h2 := hband.2.2 ⟨k₁, hk1_lt⟩ (by dsimp only; omega)
    linarith
  have hb_gap : spec' ⟨k₁ - 1, by omega⟩ < spec' ⟨k₁, hk1_lt⟩ := by
    have h1 := hband'.2.1 ⟨k₁ - 1, by omega⟩ (by dsimp only; omega)
    have h2 := hband'.2.2 ⟨k₁, hk1_lt⟩ (by dsimp only; omega)
    linarith
  have hblk := (isOptimalBistochasticPlan_block_zero hk1_pos hk1_lt hspec.2.1 hspec'.2.1
    ha_gap hb_gap hT).1
  let L := (gridShift1 s ψ φ * d₁ - 2 * s * δ) / (d₁ + 2 * δ)
  let U := (gridShift1 s ψ φ * d₁ + 2 * s * δ) / (d₁ - 2 * δ)
  have hU_pos : 0 < U := div_pos (by nlinarith) hd1_sub_pos
  have hmem_head : ∀ i : Fin m, i.1 < k₁ → multDeathShift T spec spec' i ∈ Set.Icc L U := by
    intro i hi
    have hspec_i_lo : d₁ - 2 * δ < spec i := (hband.1 i).2
    have hspec_i_hi : spec i < d₁ + 2 * δ := hband.2.1 i hi
    have hspec_i_pos : 0 < spec i := (hband.1 i).1
    rw [Set.mem_Icc, multDeathShift_def]
    constructor
    · by_cases hL_pos : 0 < L
      · have hnum_pos : 0 < gridShift1 s ψ φ * d₁ - 2 * s * δ := by
          by_contra hle
          push Not at hle
          linarith [div_nonpos_of_nonpos_of_nonneg hle hd1_add_pos.le]
        have hsum_ge : Real.log L ≤ ∑ j : Fin m, T i j * Real.log (spec' j / spec i) := by
          have hterm : ∀ j : Fin m,
              T i j * Real.log L ≤ T i j * Real.log (spec' j / spec i) := fun j ↦ by
            by_cases hj : j.1 < k₁
            · have hspec'_lo : gridShift1 s ψ φ * d₁ - 2 * s * δ < spec' j := (hband'.1 j).2
              have hratio_ge : L ≤ spec' j / spec i := by
                rw [div_le_div_iff₀ hd1_add_pos hspec_i_pos]
                nlinarith
              exact mul_le_mul_of_nonneg_left (Real.log_le_log hL_pos hratio_ge) (hT.1.1 i j)
            · push Not at hj
              rw [hblk i j hi hj, zero_mul, zero_mul]
          calc Real.log L = (∑ j : Fin m, T i j) * Real.log L := by rw [hT.1.2.1 i, one_mul]
            _ = ∑ j : Fin m, T i j * Real.log L := Finset.sum_mul ..
            _ ≤ ∑ j : Fin m, T i j * Real.log (spec' j / spec i) :=
              Finset.sum_le_sum fun j _ ↦ hterm j
        calc L = Real.exp (Real.log L) := (Real.exp_log hL_pos).symm
          _ ≤ Real.exp (∑ j : Fin m, T i j * Real.log (spec' j / spec i)) :=
            Real.exp_le_exp.mpr hsum_ge
      · push Not at hL_pos
        exact hL_pos.trans (Real.exp_pos _).le
    · have hsum_le : ∑ j : Fin m, T i j * Real.log (spec' j / spec i) ≤ Real.log U := by
        have hterm : ∀ j : Fin m,
            T i j * Real.log (spec' j / spec i) ≤ T i j * Real.log U := fun j ↦ by
          by_cases hj : j.1 < k₁
          · have hspec'_pos : 0 < spec' j := (hband'.1 j).1
            have hspec'_hi : spec' j < gridShift1 s ψ φ * d₁ + 2 * s * δ := hband'.2.1 j hj
            have hratio_le : spec' j / spec i ≤ U := by
              rw [div_le_div_iff₀ hspec_i_pos hd1_sub_pos]
              nlinarith
            exact mul_le_mul_of_nonneg_left
              (Real.log_le_log (div_pos hspec'_pos hspec_i_pos) hratio_le) (hT.1.1 i j)
          · push Not at hj
            rw [hblk i j hi hj, zero_mul, zero_mul]
        calc ∑ j : Fin m, T i j * Real.log (spec' j / spec i)
            ≤ ∑ j : Fin m, T i j * Real.log U := Finset.sum_le_sum fun j _ ↦ hterm j
          _ = (∑ j : Fin m, T i j) * Real.log U := (Finset.sum_mul ..).symm
          _ = Real.log U := by rw [hT.1.2.1 i, one_mul]
      calc Real.exp (∑ j : Fin m, T i j * Real.log (spec' j / spec i))
          ≤ Real.exp (Real.log U) := Real.exp_le_exp.mpr hsum_le
        _ = U := Real.exp_log hU_pos
  refine ⟨hmem_head, ?_⟩
  rw [unweightedShiftIntervalMass_def]
  have hcard_k1 : (Finset.univ.filter fun i : Fin m ↦ i.1 < k₁).card = k₁ := by
    have hbij : (Finset.univ.filter fun i : Fin m ↦ i.1 < k₁).card =
        (Finset.univ : Finset (Fin k₁)).card := by
      refine Finset.card_bij
        (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := k₁)) h))
        (fun j _ ↦ ⟨⟨j.1, lt_trans j.2 hk1_lt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
    simpa using hbij
  change k₁ ≤ _
  rw [← hcard_k1]
  refine Finset.card_le_card_of_injOn (fun i ↦ i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ h)
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hmem_head i hi

end NoisyGridTheorem

/-! ### Theorem A.1 Erratum Counterexample and Non-Vacuity Instantiation -/

section NoisyGridExamples

/-- **Counterexample showing $2\delta < d_1$ is required on noisy grids**:
on a $2 \times 2$ orthogonal grid with $d_1 = 1$, $d_2 = 10$, $\delta = 3/5$, $s = 2$,
$\varphi = \psi = 0$, and zero noise $\varepsilon \equiv 0$, every explicitly stated hypothesis
$d_1 + \delta < d_2 - \delta$, $1 \le s \le (d_2 - 2\delta)/(d_1 + 2\delta)$, and
$\|\varepsilon(p)\| < \delta$ holds, yet $d_1 - 2\delta = -1/5 < 0$ makes the interval
$[(s_1 d_1 - 2s\delta)/(d_1 + 2\delta), (s_1 d_1 + 2s\delta)/(d_1 - 2\delta)] = [-2/11, -22]$
empty, giving interval mass $0 \ne (n_1 - 1)n_2 = 2$. -/
theorem noisyGrid_largeNoise_counterexample :
    let d₁ : ℝ := 1
    let d₂ : ℝ := 10
    let δ : ℝ := 3 / 5
    let s : ℝ := 2
    let ε : Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let I := Set.Icc
      ((gridShift1 s 0 0 * d₁ - 2 * s * δ) / (d₁ + 2 * δ))
      ((gridShift1 s 0 0 * d₁ + 2 * s * δ) / (d₁ - 2 * δ))
    (d₁ + δ < d₂ - δ) ∧
      (1 ≤ s ∧ s ≤ (d₂ - 2 * δ) / (d₁ + 2 * δ)) ∧
      (∀ p, ‖ε p‖ < δ) ∧
      ∃ (spec spec' : Fin (Fintype.card (Fin 2 × Fin 2) - 1) → ℝ),
        IsZeroDeathSpectrum (noisyGridDist 2 2 0 d₁ d₂ ε) spec ∧
        IsZeroDeathSpectrum (scaledNoisyGridDist 2 2 0 d₁ d₂ 0 s ε) spec' ∧
        IsOptimalBistochasticPlan spec spec' (permTransportPlan 1) ∧
        unweightedShiftIntervalMass (multDeathShift (permTransportPlan 1) spec spec') I = 0 := by
  classical
  dsimp only
  have hs1 : gridShift1 2 0 0 = 2 := (gridShift_aligned (by norm_num) 0).1
  have hI_empty :
      Set.Icc
        ((gridShift1 2 0 0 * 1 - 2 * 2 * (3 / 5)) / (1 + 2 * (3 / 5)))
        ((gridShift1 2 0 0 * 1 + 2 * 2 * (3 / 5)) / (1 - 2 * (3 / 5))) = ∅ := by
    rw [hs1, Set.Icc_eq_empty_iff]
    norm_num
  have hdist0 : noisyGridDist 2 2 0 1 10 (fun _ ↦ 0) = gridDist 2 2 0 1 10 := by
    ext p q
    simp [noisyGridDist_def, gridDist_def, noisyGrid_def]
  have hsdist0 : scaledNoisyGridDist 2 2 0 1 10 0 2 (fun _ ↦ 0) =
      scaledGridDist 2 2 0 1 10 0 2 := by
    ext p q
    simp [scaledNoisyGridDist_def, scaledGridDist_def, noisyGrid_def]
  have hspec := isZeroDeathSpectrum_gridDist (n₁ := 2) (n₂ := 2) (by omega) (by omega) 0
    one_pos (by norm_num : (1 : ℝ) < 10)
  have hspec' := isZeroDeathSpectrum_scaledGridDist (n₁ := 2) (n₂ := 2) (by omega) (by omega) 0 0
    one_pos (by norm_num : (1 : ℝ) < 10) (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
    (noDiagonalShortcut_aligned one_pos 10 0 2)
  rw [← hdist0] at hspec
  rw [← hsdist0] at hspec'
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, fun _ ↦ by norm_num,
    twoStepSpectrum 2 2 1 10,
    twoStepSpectrum 2 2 (gridShift1 2 0 0 * 1) (gridShift2 2 0 0 * 10),
    hspec, hspec', isOptimalBistochasticPlan_id_of_monotone hspec.2.1 hspec'.2.1, ?_⟩
  rw [unweightedShiftIntervalMass_def, hI_empty]
  simp

/-- **Non-vacuity instantiation on a noisy grid**: on a $2 \times 2$ grid with $d_1 = 2$,
$d_2 = 10$, $\delta = 1/4$, oblique probing angle $\psi = \pi/4$, scaling factor $s = 2$, and
nonzero additive perturbation $\varepsilon(0, 0) = (1/8, 0)$, the hypotheses of
`noisyGrid_shiftIntervalMass` are jointly satisfied and produce unweighted interval mass at least
$(n_1 - 1)n_2 = 2$. -/
theorem noisyGrid_nonvacuous_example :
    let ε : Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ if p = (0, 0) then !₂[(1 / 8 : ℝ), 0] else 0
    let I := Set.Icc
      ((gridShift1 2 (Real.pi / 4) 0 * 2 - 2 * 2 * (1 / 4)) / (2 + 2 * (1 / 4)))
      ((gridShift1 2 (Real.pi / 4) 0 * 2 + 2 * 2 * (1 / 4)) / (2 - 2 * (1 / 4)))
    ε (0, 0) ≠ 0 ∧
      ∃ (spec spec' : Fin (Fintype.card (Fin 2 × Fin 2) - 1) → ℝ),
        IsZeroDeathSpectrum (noisyGridDist 2 2 0 2 10 ε) spec ∧
        IsZeroDeathSpectrum (scaledNoisyGridDist 2 2 0 2 10 (Real.pi / 4) 2 ε) spec' ∧
        IsOptimalBistochasticPlan spec spec' (permTransportPlan 1) ∧
        2 ≤ unweightedShiftIntervalMass (multDeathShift (permTransportPlan 1) spec spec') I := by
  classical
  let ε : Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ if p = (0, 0) then !₂[(1 / 8 : ℝ), 0] else 0
  have hε_ne : ε (0, 0) ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [ε] at h0
  have hε_bound : ∀ p : Fin 2 × Fin 2, ‖ε p‖ < 1 / 4 := by
    intro p
    dsimp only [ε]
    split_ifs
    · have hsq : ‖(!₂[(1 / 8 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (1 / 8) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        norm_num
      have hnn : 0 ≤ ‖(!₂[(1 / 8 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ := norm_nonneg _
      nlinarith
    · norm_num
  obtain ⟨spec, hspec⟩ := exists_isZeroDeathSpectrum (noisyGridDist_symm 2 2 0 2 10 ε)
    (fun _ _ ↦ dist_nonneg)
  obtain ⟨spec', hspec'⟩ := exists_isZeroDeathSpectrum
    (scaledNoisyGridDist_symm 2 2 0 2 10 (Real.pi / 4) 2 ε) (fun _ _ ↦ dist_nonneg)
  have hT := isOptimalBistochasticPlan_id_of_monotone hspec.2.1 hspec'.2.1
  have hthm := noisyGrid_shiftIntervalMass (n₁ := 2) (n₂ := 2) (by omega) (by omega)
    0 (Real.pi / 4) (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 10)
    (by norm_num : 2 * (1 / 4 : ℝ) < 2) (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
    hε_bound hspec hspec' hT
  exact ⟨hε_ne, spec, spec', hspec, hspec', hT, hthm.2⟩

end NoisyGridExamples

end Papers.arxiv_2310_16437
