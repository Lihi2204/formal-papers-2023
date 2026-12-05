module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Durea, Elena-Andreea Florea, "Conic
   cancellation laws and some applications", arXiv:2307.07185, https://arxiv.org/abs/2307.07185.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SetOptimization.ConeCompact

import PaperLib.Optimization.Conic.Duality
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Repaired Finite-Dimensional and Normed Conic Cancellation Laws

Sharp repaired conic Rådström cancellation theorems addressing the unguarded finite-dimensional
statement of `arXiv:2307.07185v1` disproved in
`Papers.arxiv-2307.07185.ErrataCounterexamples`:

1. **Polyhedral cones (`radstrom_cancel_finiteDim_of_isPolyhedral`)**: in any finite-dimensional
   real normed space `E`, if `(K : PointedCone ℝ E).FG` and `C` is `K`-sequentially compact, then
   `A + C ⊆ C + B + K` implies `A ⊆ convexHull ℝ B + K`.
2. **Norm-bounded `K`-sequentially compact `C`
   (`radstrom_cancel_finiteDim_of_isBounded_isKSeqCompact`)**: in any finite-dimensional real normed
   space `E`, if `C` is norm-bounded and `K`-sequentially compact, then `A + C ⊆ C + B + K`
   implies `A ⊆ convexHull ℝ B + K`.
3. **General normed spaces with `K`-closed convex hull
   (`radstrom_cancel_of_isKClosed_convexHull`)**: in any real normed space `E`, if
   `K.IsKClosed (convexHull ℝ B)` and `C` is `K`-bounded, then `A + C ⊆ C + B + K` implies
   `A ⊆ convexHull ℝ B + K` (specializing in finite dimension to compact `B` via
   `radstrom_cancel_finiteDim_of_isCompact_B`).

## Main declarations

- `Papers.arxiv_2307_07185.radstrom_cancel_finiteDim_of_isPolyhedral`
- `Papers.arxiv_2307_07185.radstrom_cancel_finiteDim_of_isBounded_isKSeqCompact`
- `Papers.arxiv_2307_07185.radstrom_cancel_of_isKClosed_convexHull`
- `Papers.arxiv_2307_07185.radstrom_cancel_finiteDim_of_isCompact_B`

## Source correspondence

Anchored to `main.tex` (`arXiv:2307.07185v1`):
- `\label{pr_Rad_finit}` (lines 623–732): sharp repaired statements restoring conic cancellation in
  finite-dimensional and general real normed spaces.

## Formalization Notes

In `main.tex` (`arXiv:2307.07185v1`), `\label{pr_Rad_finit}`
(lines 623–732) claims that in finite dimension `K`-sequential compactness of `C` alone suffices
for `A + C ⊆ C + B + K` to imply `A ⊆ convexHull ℝ B + K`. Because `C` need not be norm-bounded,
bounded linear regularity along a supporting hyperplane fails for non-polyhedral cones (see
`ErrataCounterexamples.lean`). Each of the three additional hypotheses proved here restores the
cancellation conclusion.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2307_07185

private lemma exists_isMinOn_inner_of_isKSeqCompact
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ProperCone ℝ E} {C : Set E} (hC : K.IsKSeqCompact C)
    {x₀ : E} (hx₀ : ∀ k ∈ K, 0 ≤ ⟪x₀, k⟫_ℝ) :
    ∃ cbar ∈ C, ∀ c ∈ C, ⟪x₀, cbar⟫_ℝ ≤ ⟪x₀, c⟫_ℝ := by
  obtain ⟨⟨c₀, hc₀⟩, M, hMbdd, hCM⟩ := hC.isKBounded
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hMbdd
  let f : E → ℝ := fun c ↦ ⟪x₀, c⟫_ℝ
  have hBdd : BddBelow (f '' C) := by
    refine ⟨-(‖x₀‖ * R), ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨m, hm, k, hk, rfl⟩ := Set.mem_add.mp (hCM hc)
    have hm_norm : ‖m‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hm
    have hcs : -(‖x₀‖ * R) ≤ ⟪x₀, m⟫_ℝ := by
      have h1 : -(‖x₀‖ * ‖m‖) ≤ ⟪x₀, m⟫_ℝ := (abs_le.mp (abs_real_inner_le_norm x₀ m)).1
      have h2 : ‖x₀‖ * ‖m‖ ≤ ‖x₀‖ * R := mul_le_mul_of_nonneg_left hm_norm (norm_nonneg x₀)
      linarith
    have hk_nn : 0 ≤ ⟪x₀, k⟫_ℝ := hx₀ k hk
    change -(‖x₀‖ * R) ≤ ⟪x₀, m + k⟫_ℝ
    rw [inner_add_right]
    linarith
  let α : ℝ := sInf (f '' C)
  have hmem_ex : ∀ n : ℕ, ∃ c ∈ C, f c < α + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt : α < α + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right α (by positivity)
    obtain ⟨_, ⟨c, hc, rfl⟩, hfc⟩ := (csInf_lt_iff hBdd ⟨f c₀, c₀, hc₀, rfl⟩).mp hlt
    exact ⟨c, hc, hfc⟩
  choose c hc hfc using hmem_ex
  obtain ⟨k, hk, cbar, hcbar, φ, hφ, hconv⟩ := hC.2 c hc
  have hlim_f : Tendsto (fun n ↦ f (c (φ n) - k (φ n))) atTop (𝓝 (f cbar)) :=
    ((continuous_const.inner continuous_id).tendsto cbar).comp hconv
  have hlim_ub : Tendsto (fun n : ℕ ↦ α + 1 / ((n : ℝ) + 1)) atTop (𝓝 α) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hle_ev : ∀ n : ℕ, f (c (φ n) - k (φ n)) ≤ α + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hsub_eq : f (c (φ n) - k (φ n)) = f (c (φ n)) - f (k (φ n)) := inner_sub_right _ _ _
    have hk_nn : 0 ≤ f (k (φ n)) := hx₀ _ (hk (φ n))
    have hnat : (n : ℝ) + 1 ≤ (φ n : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ (hφ.id_le n)
    have hdiv : 1 / ((φ n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) hnat
    linarith [hfc (φ n)]
  have hcbar_le : f cbar ≤ α :=
    le_of_tendsto_of_tendsto hlim_f hlim_ub (Eventually.of_forall hle_ev)
  refine ⟨cbar, hcbar, fun y hy ↦ ?_⟩
  exact hcbar_le.trans (csInf_le hBdd ⟨y, hy, rfl⟩)

private lemma mem_orthogonal_span_singleton_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x₀ u : E} :
    u ∈ (Submodule.span ℝ {x₀})ᗮ ↔ ⟪x₀, u⟫_ℝ = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h ↦ h x₀ (Submodule.subset_span rfl), fun h v hv ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [real_inner_smul_left, h, mul_zero]

private lemma exists_hyperplane_slice_of_not_mem
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : ProperCone ℝ E} {B C : Set E} (d : ℕ) (hdim : Module.finrank ℝ E = d + 1)
    (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B)
    (hC_seq : K.IsKSeqCompact C) (hsub : C ⊆ C + B + (K : Set E))
    (h0_not : (0 : E) ∉ B + (K : Set E)) :
    ∃ (x₀ : E) (cbar : E),
      let Z := (Submodule.span ℝ {x₀})ᗮ
      let C' := (-cbar) +ᵥ C
      x₀ ≠ 0 ∧ (∀ b ∈ B, 0 ≤ ⟪x₀, b⟫_ℝ) ∧ (∀ k ∈ K, 0 ≤ ⟪x₀, k⟫_ℝ) ∧
        cbar ∈ C ∧ (∀ c' ∈ C', 0 ≤ ⟪x₀, c'⟫_ℝ) ∧
        Module.finrank ℝ Z = d ∧
        (Z.subtypeL ⁻¹' B).Nonempty ∧ Convex ℝ (Z.subtypeL ⁻¹' B) ∧
        (0 : Z) ∈ Z.subtypeL ⁻¹' C' ∧ K.IsKSeqCompact C' ∧
        Z.subtypeL ⁻¹' C' ⊆
          Z.subtypeL ⁻¹' C' + Z.subtypeL ⁻¹' B + (K.comap Z.subtypeL : Set Z) := by
  have hW_conv : Convex ℝ (B + (K : Set E)) := hB_conv.add K.convex
  have hW_ne : (B + (K : Set E)).Nonempty := hB_ne.add ⟨0, K.zero_mem⟩
  obtain ⟨x₀, hx₀_ne, hx₀_sep⟩ := hW_conv.exists_ne_zero_forall_inner_nonneg hW_ne h0_not
  have hx₀_B : ∀ b ∈ B, 0 ≤ ⟪x₀, b⟫_ℝ := fun b hb ↦
    hx₀_sep b ⟨b, hb, 0, K.zero_mem, add_zero b⟩
  have hx₀_K : ∀ k ∈ K, 0 ≤ ⟪x₀, k⟫_ℝ := fun k hk ↦ by
    obtain ⟨b₀, hb₀⟩ := hB_ne
    by_contra hneg
    push Not at hneg
    let t : ℝ := (|⟪x₀, b₀⟫_ℝ| + 1) / (-⟪x₀, k⟫_ℝ)
    have ht : 0 < t := div_pos (by positivity) (neg_pos.mpr hneg)
    have hmem : b₀ + t • k ∈ B + (K : Set E) :=
      ⟨b₀, hb₀, t • k, K.smul_mem hk ht.le, rfl⟩
    have hle := hx₀_sep _ hmem
    rw [inner_add_right, inner_smul_right] at hle
    have hcancel : t * ⟪x₀, k⟫_ℝ = -(|⟪x₀, b₀⟫_ℝ| + 1) := by
      have hk0 : ⟪x₀, k⟫_ℝ ≠ 0 := hneg.ne
      dsimp [t]; field_simp
    linarith [le_abs_self ⟪x₀, b₀⟫_ℝ]
  obtain ⟨cbar, hcbar, hmin⟩ := exists_isMinOn_inner_of_isKSeqCompact hC_seq hx₀_K
  let Z : Submodule ℝ E := (Submodule.span ℝ {x₀})ᗮ
  let C' : Set E := (-cbar) +ᵥ C
  have hC'_nonneg : ∀ c' ∈ C', 0 ≤ ⟪x₀, c'⟫_ℝ := by
    rintro _ ⟨c, hc, rfl⟩
    change 0 ≤ ⟪x₀, -cbar + c⟫_ℝ
    rw [inner_add_right, inner_neg_right]
    linarith [hmin c hc]
  have hC'_seq : K.IsKSeqCompact C' := hC_seq.vadd (-cbar)
  have hC'_sub : C' ⊆ C' + B + (K : Set E) := by
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨_, ⟨c₁, hc₁, b, hb, rfl⟩, k, hk, hcbk⟩ := Set.mem_add.mp (hsub hc)
    refine ⟨(-cbar + c₁) + b, Set.add_mem_add ⟨c₁, hc₁, rfl⟩ hb, k, hk, ?_⟩
    dsimp only at hcbk ⊢
    change -cbar + c₁ + b + k = -cbar + c
    rw [← hcbk]; abel_nf
  have h0_C' : (0 : E) ∈ C' := ⟨cbar, hcbar, by simp⟩
  have hdimZ : Module.finrank ℝ Z = d := by
    have hspan : Module.finrank ℝ (Submodule.span ℝ {x₀}) = 1 :=
      finrank_span_singleton hx₀_ne
    have hsum := (Submodule.span ℝ {x₀}).finrank_add_finrank_orthogonal
    change Module.finrank ℝ (Submodule.span ℝ {x₀}) + Module.finrank ℝ Z =
      Module.finrank ℝ E at hsum
    rw [hspan, hdim] at hsum
    omega
  have h0_split : ∀ y ∈ C', ∀ c₁ ∈ C', ∀ b ∈ B, ∀ k ∈ K,
      y ∈ Z → y = c₁ + b + k → c₁ ∈ Z ∧ b ∈ Z ∧ k ∈ Z := by
    intro y hy c₁ hc₁ b hb k hk hyZ hy_eq
    have hy0 : ⟪x₀, y⟫_ℝ = 0 := mem_orthogonal_span_singleton_iff.mp hyZ
    have hc1_nn : 0 ≤ ⟪x₀, c₁⟫_ℝ := hC'_nonneg c₁ hc₁
    have hb_nn : 0 ≤ ⟪x₀, b⟫_ℝ := hx₀_B b hb
    have hk_nn : 0 ≤ ⟪x₀, k⟫_ℝ := hx₀_K k hk
    have hsum_0 : ⟪x₀, c₁⟫_ℝ + ⟪x₀, b⟫_ℝ + ⟪x₀, k⟫_ℝ = 0 := by
      calc ⟪x₀, c₁⟫_ℝ + ⟪x₀, b⟫_ℝ + ⟪x₀, k⟫_ℝ
          = ⟪x₀, c₁ + b + k⟫_ℝ := by simp only [inner_add_right]
        _ = ⟪x₀, y⟫_ℝ := by rw [← hy_eq]
        _ = 0 := hy0
    refine ⟨mem_orthogonal_span_singleton_iff.mpr (by linarith),
      mem_orthogonal_span_singleton_iff.mpr (by linarith),
      mem_orthogonal_span_singleton_iff.mpr (by linarith)⟩
  have hB₁_ne : (Z.subtypeL ⁻¹' B).Nonempty := by
    obtain ⟨_, ⟨c₁, hc₁, b, hb, rfl⟩, k, hk, h0eq⟩ := Set.mem_add.mp (hC'_sub h0_C')
    have hZ := (h0_split 0 h0_C' c₁ hc₁ b hb k hk Z.zero_mem h0eq.symm).2.1
    exact ⟨⟨b, hZ⟩, hb⟩
  have hC₁_sub : Z.subtypeL ⁻¹' C' ⊆
      Z.subtypeL ⁻¹' C' + Z.subtypeL ⁻¹' B + (K.comap Z.subtypeL : Set Z) := by
    intro y hy
    obtain ⟨_, ⟨c₁, hc₁, b, hb, rfl⟩, k, hk, hy_eq⟩ := Set.mem_add.mp (hC'_sub hy)
    obtain ⟨hc₁Z, hbZ, hkZ⟩ := h0_split (Z.subtypeL y) hy c₁ hc₁ b hb k hk y.2 hy_eq.symm
    refine ⟨⟨c₁, hc₁Z⟩ + ⟨b, hbZ⟩, Set.add_mem_add hc₁ hb, ⟨k, hkZ⟩, ?_, ?_⟩
    · exact ProperCone.mem_comap.mpr hk
    · ext; exact hy_eq
  refine ⟨x₀, cbar, hx₀_ne, hx₀_B, hx₀_K, hcbar, hC'_nonneg, hdimZ,
    hB₁_ne, hB_conv.linear_preimage Z.subtypeL.toLinearMap, h0_C', hC'_seq, hC₁_sub⟩

private lemma polyhedral_face_fg_and_error_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ProperCone ℝ E} (hKfg : (K : PointedCone ℝ E).FG)
    {x₀ : E} (hx₀ : ∀ k ∈ K, 0 ≤ ⟪x₀, k⟫_ℝ) :
    let Z := (Submodule.span ℝ {x₀})ᗮ
    (K.comap Z.subtypeL : PointedCone ℝ Z).FG ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ k ∈ K, ∃ k' ∈ K, k' ∈ Z ∧ ‖k - k'‖ ≤ M * ⟪x₀, k⟫_ℝ := by
  classical
  let Z := (Submodule.span ℝ {x₀})ᗮ
  obtain ⟨S, hS⟩ := hKfg
  have hSK : ∀ s ∈ S, s ∈ K := fun s hs ↦ by
    change s ∈ (K : PointedCone ℝ E)
    rw [← hS]
    exact Submodule.subset_span hs
  let S₀ : Finset E := S.filter (fun s ↦ ⟪x₀, s⟫_ℝ = 0)
  let Spos : Finset E := S.filter (fun s ↦ 0 < ⟪x₀, s⟫_ℝ)
  have hS_part : ∀ s ∈ S, s ∈ S₀ ∨ s ∈ Spos := fun s hs ↦ by
    rcases (hx₀ s (hSK s hs)).eq_or_lt with heq | hlt
    · exact Or.inl (Finset.mem_filter.mpr ⟨hs, heq.symm⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hs, hlt⟩)
  have hS₀_Z : ∀ s ∈ S₀, s ∈ Z := fun s hs ↦
    mem_orthogonal_span_singleton_iff.mpr (Finset.mem_filter.mp hs).2
  let S₁ : Finset Z := S₀.attach.image fun s ↦ ⟨s.1, hS₀_Z s.1 s.2⟩
  have hK₁_fg : (K.comap Z.subtypeL : PointedCone ℝ Z).FG := by
    refine ⟨S₁, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      rintro z hz
      rw [Finset.coe_image, Set.mem_image] at hz
      obtain ⟨s, -, rfl⟩ := hz
      exact hSK s.1 (Finset.mem_filter.mp s.2).1
    · intro z hz
      have hzK : (z : E) ∈ (K : PointedCone ℝ E) := hz
      rw [← hS, Submodule.mem_span_finset] at hzK
      obtain ⟨c, _, hcsum⟩ := hzK
      have h0 : ⟪x₀, (z : E)⟫_ℝ = 0 := mem_orthogonal_span_singleton_iff.mp z.2
      have hsum_inner : ∑ s ∈ S, (c s : ℝ) * ⟪x₀, s⟫_ℝ = 0 := by
        have heq : ⟪x₀, ∑ s ∈ S, c s • s⟫_ℝ = 0 := by
          simpa [hcsum] using h0
        rw [inner_sum] at heq
        have heq' : ∑ s ∈ S, ⟪x₀, c s • s⟫_ℝ = ∑ s ∈ S, (c s : ℝ) * ⟪x₀, s⟫_ℝ :=
          Finset.sum_congr rfl fun s _ ↦ real_inner_smul_right x₀ s (c s : ℝ)
        exact heq'.symm.trans heq
      have hterm_0 : ∀ s ∈ S, (c s : ℝ) * ⟪x₀, s⟫_ℝ = 0 := by
        rw [Finset.sum_eq_zero_iff_of_nonneg] at hsum_inner
        · exact hsum_inner
        · intro s hs; exact mul_nonneg (c s).2 (hx₀ s (hSK s hs))
      have hS₀_sub : ∀ s ∈ S, (c s : ℝ) • s ≠ 0 → s ∈ S₀ := fun s hs hne ↦ by
        refine Finset.mem_filter.mpr ⟨hs, ?_⟩
        rcases mul_eq_zero.mp (hterm_0 s hs) with hc0 | hs0
        · exact absurd (by simp [hc0]) hne
        · exact hs0
      have hz_eq : z = ∑ s ∈ S₀.attach, c s.1 • ⟨s.1, hS₀_Z s.1 s.2⟩ := by
        ext
        have hcoe : ((∑ s ∈ S₀.attach, c s.1 • ⟨s.1, hS₀_Z s.1 s.2⟩ : Z) : E) =
            ∑ s ∈ S₀, (c s : ℝ) • s := by
          push_cast
          exact Finset.sum_attach (s := S₀) (f := fun s ↦ (c s : ℝ) • s)
        have hsum_sub : ∑ s ∈ S₀, (c s : ℝ) • s = ∑ s ∈ S, (c s : ℝ) • s := by
          rw [← Finset.sum_filter_add_sum_filter_not S (fun s ↦ ⟪x₀, s⟫_ℝ = 0)]
          have hrem : ∑ s ∈ S.filter (fun s ↦ ⟪x₀, s⟫_ℝ ≠ 0), (c s : ℝ) • s = 0 := by
            refine Finset.sum_eq_zero fun s hs ↦ ?_
            obtain ⟨hsS, hsne⟩ := Finset.mem_filter.mp hs
            by_contra hne
            exact hsne (Finset.mem_filter.mp (hS₀_sub s hsS hne)).2
          rw [hrem, add_zero]
        rw [hcoe, hsum_sub]
        exact hcsum.symm
      rw [hz_eq]
      exact Submodule.sum_mem _ fun s _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨s, Finset.mem_attach _ _, rfl⟩)))
  refine ⟨hK₁_fg, ?_⟩
  by_cases hSpos : Spos.Nonempty
  · let δ : ℝ := Spos.inf' hSpos (fun s ↦ ⟪x₀, s⟫_ℝ)
    let M_S : ℝ := Spos.sup' hSpos (fun s ↦ ‖s‖)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hSpos).mpr fun s hs ↦ (Finset.mem_filter.mp hs).2
    have hMS_nn : 0 ≤ M_S := by
      obtain ⟨s, hs⟩ := hSpos
      exact (norm_nonneg s).trans (Finset.le_sup' (fun s ↦ ‖s‖) hs)
    refine ⟨M_S / δ, div_nonneg hMS_nn hδ_pos.le, fun k hk ↦ ?_⟩
    have hk_pt : k ∈ (K : PointedCone ℝ E) := hk
    rw [← hS, Submodule.mem_span_finset] at hk_pt
    obtain ⟨c, -, hcsum⟩ := hk_pt
    let k' : E := ∑ s ∈ S₀, (c s : ℝ) • s
    have hk'_mem : k' ∈ K := by
      change k' ∈ (K : PointedCone ℝ E)
      rw [← hS]
      exact Submodule.sum_mem _ fun s hs ↦
        Submodule.smul_mem _ (c s) (Submodule.subset_span (Finset.mem_filter.mp hs).1)
    have hk'_Z : k' ∈ Z :=
      Submodule.sum_mem _ fun s hs ↦ Z.smul_mem (c s : ℝ) (hS₀_Z s hs)
    have hdisj : Disjoint S₀ Spos := Finset.disjoint_filter.mpr fun s _ h1 h2 ↦ h2.ne' h1
    have hunion : S₀ ∪ Spos = S := by
      ext s; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases Finset.mem_union.mp h with h0 | hpos
        · exact (Finset.mem_filter.mp h0).1
        · exact (Finset.mem_filter.mp hpos).1
      · rcases hS_part s h with h0 | hpos
        · exact Finset.mem_union_left _ h0
        · exact Finset.mem_union_right _ hpos
    have hk_split : k = k' + ∑ s ∈ Spos, (c s : ℝ) • s := by
      rw [← hcsum, ← hunion, Finset.sum_union hdisj]
      rfl
    have hdiff_norm : ‖k - k'‖ ≤ M_S * ∑ s ∈ Spos, (c s : ℝ) := by
      have hdiff_eq : k - k' = ∑ s ∈ Spos, (c s : ℝ) • s := by rw [hk_split]; abel
      rw [hdiff_eq]
      calc ‖∑ s ∈ Spos, (c s : ℝ) • s‖
          ≤ ∑ s ∈ Spos, ‖(c s : ℝ) • s‖ := norm_sum_le _ _
        _ = ∑ s ∈ Spos, (c s : ℝ) * ‖s‖ := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (c s).2]
        _ ≤ ∑ s ∈ Spos, (c s : ℝ) * M_S := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun s ↦ ‖s‖) hs) (c s).2
        _ = M_S * ∑ s ∈ Spos, (c s : ℝ) := by rw [← Finset.sum_mul, mul_comm]
    have hinner_lb : δ * ∑ s ∈ Spos, (c s : ℝ) ≤ ⟪x₀, k⟫_ℝ := by
      rw [hk_split, inner_add_right, mem_orthogonal_span_singleton_iff.mp hk'_Z, zero_add,
        inner_sum]
      calc δ * ∑ s ∈ Spos, (c s : ℝ) = ∑ s ∈ Spos, (c s : ℝ) * δ := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ ∑ s ∈ Spos, (c s : ℝ) * ⟪x₀, s⟫_ℝ := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            exact mul_le_mul_of_nonneg_left (Finset.inf'_le (fun s ↦ ⟪x₀, s⟫_ℝ) hs) (c s).2
        _ = ∑ s ∈ Spos, ⟪x₀, (c s : ℝ) • s⟫_ℝ := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [inner_smul_right]
    refine ⟨k', hk'_mem, hk'_Z, ?_⟩
    calc ‖k - k'‖ ≤ M_S * ∑ s ∈ Spos, (c s : ℝ) := hdiff_norm
      _ = (M_S / δ) * (δ * ∑ s ∈ Spos, (c s : ℝ)) := by
          have hδ0 : δ ≠ 0 := hδ_pos.ne'
          field_simp
      _ ≤ (M_S / δ) * ⟪x₀, k⟫_ℝ :=
          mul_le_mul_of_nonneg_left hinner_lb (div_nonneg hMS_nn hδ_pos.le)
  · refine ⟨0, le_rfl, fun k hk ↦ ?_⟩
    have hk_pt : k ∈ (K : PointedCone ℝ E) := hk
    rw [← hS, Submodule.mem_span_finset] at hk_pt
    obtain ⟨c, -, hcsum⟩ := hk_pt
    have hk_Z : k ∈ Z := by
      rw [← hcsum]
      refine Submodule.sum_mem _ fun s hs ↦ ?_
      rcases hS_part s hs with h0 | hpos
      · exact Z.smul_mem (c s : ℝ) (hS₀_Z s h0)
      · exact absurd ⟨s, hpos⟩ hSpos
    exact ⟨k, hk, hk_Z, by simp [sub_self]⟩

private lemma radstrom_cancel_fg_aux (d : ℕ) :
    ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = d →
      ∀ {K : ProperCone ℝ E}, (K : PointedCone ℝ E).FG →
      ∀ {B C : Set E}, B.Nonempty → Convex ℝ B → (0 : E) ∈ C → K.IsKSeqCompact C →
        C ⊆ C + B + (K : Set E) → (0 : E) ∈ B + (K : Set E) := by
  induction d with
  | zero =>
    intro E _ _ _ hdim K _ B C hB_ne _ _ _ _
    have : Subsingleton E := Module.finrank_zero_iff.mp hdim
    obtain ⟨b, hb⟩ := hB_ne
    exact ⟨b, hb, 0, K.zero_mem, Subsingleton.elim _ _⟩
  | succ d ih =>
    intro E _ _ _ hdim K hKfg B C hB_ne hB_conv _ hC_seq hsub
    by_contra h0_not
    obtain ⟨x₀, cbar, _, _, hx₀_K, _, hC'_nonneg, hdimZ, hB₁_ne, hB₁_conv,
      h0_C₁, hC'_seq, hC₁_sub⟩ :=
      exists_hyperplane_slice_of_not_mem d hdim hB_ne hB_conv hC_seq hsub h0_not
    let Z := (Submodule.span ℝ {x₀})ᗮ
    let C' := (-cbar) +ᵥ C
    obtain ⟨hK₁fg, M, _, hbound⟩ := polyhedral_face_fg_and_error_bound hKfg hx₀_K
    have hC₁_seq : (K.comap Z.subtypeL).IsKSeqCompact (Z.subtypeL ⁻¹' C') := by
      refine ⟨⟨0, h0_C₁⟩, fun a ha ↦ ?_⟩
      obtain ⟨k, hk, u, hu, φ, hφ, hconv⟩ :=
        hC'_seq.2 (fun n ↦ Z.subtypeL (a n)) fun n ↦ ha n
      have hu_inner : ⟪x₀, u⟫_ℝ = 0 := by
        have hlim : Tendsto (fun n ↦ ⟪x₀, Z.subtypeL (a (φ n)) - k (φ n)⟫_ℝ) atTop
            (𝓝 ⟪x₀, u⟫_ℝ) :=
          ((continuous_const.inner continuous_id).tendsto u).comp hconv
        have hle0 : ∀ n, ⟪x₀, Z.subtypeL (a (φ n)) - k (φ n)⟫_ℝ ≤ 0 := fun n ↦ by
          have haZ : ⟪x₀, (a (φ n) : E)⟫_ℝ = 0 :=
            mem_orthogonal_span_singleton_iff.mp (a (φ n)).2
          rw [inner_sub_right]
          have ha0 : ⟪x₀, Z.subtypeL (a (φ n))⟫_ℝ = 0 := haZ
          linarith [hx₀_K _ (hk (φ n))]
        have hle : ⟪x₀, u⟫_ℝ ≤ 0 := le_of_tendsto hlim (Eventually.of_forall hle0)
        exact le_antisymm hle (hC'_nonneg u hu)
      have huZ : u ∈ Z := mem_orthogonal_span_singleton_iff.mpr hu_inner
      have hk_lim : Tendsto (fun n ↦ ⟪x₀, k (φ n)⟫_ℝ) atTop (𝓝 0) := by
        have hlim : Tendsto (fun n ↦ ⟪x₀, Z.subtypeL (a (φ n)) - k (φ n)⟫_ℝ) atTop
            (𝓝 ⟪x₀, u⟫_ℝ) :=
          ((continuous_const.inner continuous_id).tendsto u).comp hconv
        rw [hu_inner] at hlim
        have hneg : Tendsto (fun n ↦ -⟪x₀, Z.subtypeL (a (φ n)) - k (φ n)⟫_ℝ) atTop (𝓝 0) := by
          simpa using hlim.neg
        refine hneg.congr fun n ↦ ?_
        have haZ : ⟪x₀, (a (φ n) : E)⟫_ℝ = 0 :=
          mem_orthogonal_span_singleton_iff.mp (a (φ n)).2
        rw [inner_sub_right]
        change -(⟪x₀, (a (φ n) : E)⟫_ℝ - ⟪x₀, k (φ n)⟫_ℝ) = ⟪x₀, k (φ n)⟫_ℝ
        rw [haZ, zero_sub, neg_neg]
      choose k' hk'K hk'Z hk'_dist using fun n ↦ hbound (k n) (hk n)
      let k₁ : ℕ → Z := fun n ↦ ⟨k' n, hk'Z n⟩
      have hk₁_mem : ∀ n, k₁ n ∈ K.comap Z.subtypeL := fun n ↦
        ProperCone.mem_comap.mpr (hk'K n)
      have hdiff_lim : Tendsto (fun n ↦ k (φ n) - Z.subtypeL (k₁ (φ n))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using hk_lim.const_mul M) (fun n ↦ norm_nonneg _) (fun n ↦ hk'_dist (φ n))
      have hsub_lim : Tendsto (fun n ↦ Z.subtypeL (a (φ n) - k₁ (φ n))) atTop (𝓝 u) := by
        have hadd := hconv.add hdiff_lim
        rw [add_zero] at hadd
        refine hadd.congr fun n ↦ ?_
        change (a (φ n) : E) - k (φ n) + (k (φ n) - k' (φ n)) = (a (φ n) : E) - k' (φ n)
        abel
      have hZ_lim : Tendsto (fun n ↦ a (φ n) - k₁ (φ n)) atTop (𝓝 ⟨u, huZ⟩) := by
        rw [tendsto_iff_norm_sub_tendsto_zero] at hsub_lim ⊢
        simpa [Submodule.coe_sub] using hsub_lim
      exact ⟨k₁, hk₁_mem, ⟨u, huZ⟩, hu, φ, hφ, hZ_lim⟩
    have h0_mem₁ := ih Z hdimZ hK₁fg hB₁_ne hB₁_conv h0_C₁ hC₁_seq hC₁_sub
    obtain ⟨b₁, hb₁, k₁, hk₁, hb₁k₁⟩ := Set.mem_add.mp h0_mem₁
    exact h0_not ⟨(b₁ : E), hb₁, (k₁ : E), ProperCone.mem_comap.mp hk₁,
      by simpa using congrArg Z.subtypeL hb₁k₁⟩

private lemma radstrom_cancel_fg_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : ProperCone ℝ E} (hKfg : (K : PointedCone ℝ E).FG) {A B C : Set E}
    (hC : K.IsKSeqCompact C) (hsub : A + C ⊆ C + B + (K : Set E)) :
    A ⊆ convexHull ℝ B + (K : Set E) := by
  intro a ha
  obtain ⟨c₀, hc₀⟩ := hC.nonempty
  obtain ⟨_, ⟨_, _, b₀, hb₀, rfl⟩, _, _, _⟩ := Set.mem_add.mp (hsub (Set.add_mem_add ha hc₀))
  let B' : Set E := (-a) +ᵥ convexHull ℝ B
  let C' : Set E := (-c₀) +ᵥ C
  have hB'_ne : B'.Nonempty := ⟨-a + b₀, b₀, subset_convexHull ℝ B hb₀, rfl⟩
  have hB'_conv : Convex ℝ B' := (convex_convexHull ℝ B).vadd (-a)
  have h0_C' : (0 : E) ∈ C' := ⟨c₀, hc₀, by simp⟩
  have hC'_seq : K.IsKSeqCompact C' := hC.vadd (-c₀)
  have hsub' : C' ⊆ C' + B' + (K : Set E) := by
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨_, ⟨c₁, hc₁, b, hb, rfl⟩, k, hk, hcbk⟩ :=
      Set.mem_add.mp (hsub (Set.add_mem_add ha hc))
    refine ⟨(-c₀ + c₁) + (-a + b),
      Set.add_mem_add ⟨c₁, hc₁, rfl⟩ ⟨b, subset_convexHull ℝ B hb, rfl⟩, k, hk, ?_⟩
    change -c₀ + c₁ + (-a + b) + k = -c₀ + c
    have hcbk' : c₁ + b + k = a + c := hcbk
    calc -c₀ + c₁ + (-a + b) + k = -c₀ - a + (c₁ + b + k) := by abel
      _ = -c₀ - a + (a + c) := by rw [hcbk']
      _ = -c₀ + c := by abel
  have h0_mem := radstrom_cancel_fg_aux (Module.finrank ℝ E) E rfl hKfg
    hB'_ne hB'_conv h0_C' hC'_seq hsub'
  obtain ⟨_, ⟨b, hb, rfl⟩, k, hk, hbk⟩ := Set.mem_add.mp h0_mem
  have hbk' : -a + b + k = 0 := hbk
  exact ⟨b, hb, k, hk, by calc b + k = a + (-a + b + k) := by abel
    _ = a := by rw [hbk', add_zero]⟩

private lemma radstrom_cancel_bdd_aux (d : ℕ) :
    ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = d →
      ∀ {K : ProperCone ℝ E} {B C : Set E},
      B.Nonempty → Convex ℝ B → (0 : E) ∈ C →
      Bornology.IsBounded C → K.IsKSeqCompact C →
        C ⊆ C + B + (K : Set E) → (0 : E) ∈ B + (K : Set E) := by
  induction d with
  | zero =>
    intro E _ _ _ hdim K B C hB_ne _ _ _ _ _
    have : Subsingleton E := Module.finrank_zero_iff.mp hdim
    obtain ⟨b, hb⟩ := hB_ne
    exact ⟨b, hb, 0, K.zero_mem, Subsingleton.elim _ _⟩
  | succ d ih =>
    intro E _ _ _ hdim K B C hB_ne hB_conv _ hCbdd hC_seq hsub
    by_contra h0_not
    obtain ⟨x₀, cbar, _, _, hx₀_K, _, hC'_nonneg, hdimZ, hB₁_ne, hB₁_conv,
      h0_C₁, hC'_seq, hC₁_sub⟩ :=
      exists_hyperplane_slice_of_not_mem d hdim hB_ne hB_conv hC_seq hsub h0_not
    let Z := (Submodule.span ℝ {x₀})ᗮ
    let C' := (-cbar) +ᵥ C
    have hC'_bdd : Bornology.IsBounded C' := by
      change Bornology.IsBounded (IsometryEquiv.addLeft (-cbar) '' C)
      exact (IsometryEquiv.addLeft (-cbar)).isometry.lipschitzWith.isBounded_image hCbdd
    have hC₁_bdd : Bornology.IsBounded (Z.subtypeL ⁻¹' C') := by
      obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hC'_bdd
      refine (Metric.isBounded_iff_subset_closedBall (0 : Z)).mpr ⟨R, fun y hy ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hy
    have hC₁_seq : (K.comap Z.subtypeL).IsKSeqCompact (Z.subtypeL ⁻¹' C') := by
      refine ⟨⟨0, h0_C₁⟩, fun a ha ↦ ?_⟩
      obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Z)).mp hC₁_bdd
      obtain ⟨u, _, φ, hφ, hconv⟩ := (isCompact_closedBall (0 : Z) R).tendsto_subseq
        (fun n ↦ hR (ha n))
      have hconvE : Tendsto (fun n ↦ Z.subtypeL (a (φ n))) atTop (𝓝 (Z.subtypeL u)) :=
        (Z.subtypeL.continuous.tendsto u).comp hconv
      have hu_mem : Z.subtypeL u ∈ C' + (K : Set E) := by
        refine hC'_seq.isKClosed.isClosed_add.mem_of_tendsto hconvE
          (Eventually.of_forall fun n ↦ ?_)
        exact ProperCone.subset_add_cone K C' (ha (φ n))
      obtain ⟨v, hvC', k₀, hk₀, hvk₀⟩ := Set.mem_add.mp hu_mem
      have hz_inner : ⟪x₀, Z.subtypeL u⟫_ℝ = 0 :=
        mem_orthogonal_span_singleton_iff.mp u.2
      have hv_nn : 0 ≤ ⟪x₀, v⟫_ℝ := hC'_nonneg v hvC'
      have hk₀_nn : 0 ≤ ⟪x₀, k₀⟫_ℝ := hx₀_K k₀ hk₀
      have hsum0 : ⟪x₀, v⟫_ℝ + ⟪x₀, k₀⟫_ℝ = 0 := by
        rw [← inner_add_right, hvk₀, hz_inner]
      have hv_Z : v ∈ Z := mem_orthogonal_span_singleton_iff.mpr (by linarith)
      have hk₀_Z : k₀ ∈ Z := mem_orthogonal_span_singleton_iff.mpr (by linarith)
      let k₁ : Z := ⟨k₀, hk₀_Z⟩
      have hk₁_mem : k₁ ∈ K.comap Z.subtypeL := ProperCone.mem_comap.mpr hk₀
      have hu_eq : u - k₁ = ⟨v, hv_Z⟩ := by
        ext
        have : v = (u : E) - k₀ := eq_sub_of_add_eq hvk₀
        exact this.symm
      refine ⟨fun _ ↦ k₁, fun _ ↦ hk₁_mem, ⟨v, hv_Z⟩, hvC', φ, hφ, ?_⟩
      simpa [hu_eq] using hconv.sub (tendsto_const_nhds (x := k₁))
    have h0_mem₁ := ih Z hdimZ hB₁_ne hB₁_conv h0_C₁ hC₁_bdd hC₁_seq hC₁_sub
    obtain ⟨b₁, hb₁, k₁, hk₁, hb₁k₁⟩ := Set.mem_add.mp h0_mem₁
    exact h0_not ⟨(b₁ : E), hb₁, (k₁ : E), ProperCone.mem_comap.mp hk₁,
      by simpa using congrArg Z.subtypeL hb₁k₁⟩

private lemma radstrom_cancel_bdd_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : ProperCone ℝ E} {A B C : Set E}
    (hCbdd : Bornology.IsBounded C) (hC : K.IsKSeqCompact C)
    (hsub : A + C ⊆ C + B + (K : Set E)) :
    A ⊆ convexHull ℝ B + (K : Set E) := by
  intro a ha
  obtain ⟨c₀, hc₀⟩ := hC.nonempty
  obtain ⟨_, ⟨_, _, b₀, hb₀, rfl⟩, _, _, _⟩ := Set.mem_add.mp (hsub (Set.add_mem_add ha hc₀))
  let B' : Set E := (-a) +ᵥ convexHull ℝ B
  let C' : Set E := (-c₀) +ᵥ C
  have hB'_ne : B'.Nonempty := ⟨-a + b₀, b₀, subset_convexHull ℝ B hb₀, rfl⟩
  have hB'_conv : Convex ℝ B' := (convex_convexHull ℝ B).vadd (-a)
  have h0_C' : (0 : E) ∈ C' := ⟨c₀, hc₀, by simp⟩
  have hC'_bdd : Bornology.IsBounded C' := by
    change Bornology.IsBounded (IsometryEquiv.addLeft (-c₀) '' C)
    exact (IsometryEquiv.addLeft (-c₀)).isometry.lipschitzWith.isBounded_image hCbdd
  have hC'_seq : K.IsKSeqCompact C' := hC.vadd (-c₀)
  have hsub' : C' ⊆ C' + B' + (K : Set E) := by
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨_, ⟨c₁, hc₁, b, hb, rfl⟩, k, hk, hcbk⟩ :=
      Set.mem_add.mp (hsub (Set.add_mem_add ha hc))
    refine ⟨(-c₀ + c₁) + (-a + b),
      Set.add_mem_add ⟨c₁, hc₁, rfl⟩ ⟨b, subset_convexHull ℝ B hb, rfl⟩, k, hk, ?_⟩
    change -c₀ + c₁ + (-a + b) + k = -c₀ + c
    have hcbk' : c₁ + b + k = a + c := hcbk
    calc -c₀ + c₁ + (-a + b) + k = -c₀ - a + (c₁ + b + k) := by abel
      _ = -c₀ - a + (a + c) := by rw [hcbk']
      _ = -c₀ + c := by abel
  have h0_mem := radstrom_cancel_bdd_aux (Module.finrank ℝ E) E rfl
    hB'_ne hB'_conv h0_C' hC'_bdd hC'_seq hsub'
  obtain ⟨_, ⟨b, hb, rfl⟩, k, hk, hbk⟩ := Set.mem_add.mp h0_mem
  have hbk' : -a + b + k = 0 := hbk
  exact ⟨b, hb, k, hk, by calc b + k = a + (-a + b + k) := by abel
    _ = a := by rw [hbk', add_zero]⟩

private noncomputable def finDimToEuclidean (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  ((Module.finBasis ℝ E).equivFun.trans
    (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ)).symm).toContinuousLinearEquiv

private lemma coe_comap_symm_eq_image {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (K : ProperCone ℝ E) :
    (K.comap (e.symm : F →L[ℝ] E) : Set F) = e '' (K : Set E) := by
  ext y
  simp only [SetLike.mem_coe, ProperCone.mem_comap, ContinuousLinearEquiv.coe_coe,
    Set.mem_image]
  exact ⟨fun h ↦ ⟨e.symm y, h, e.apply_symm_apply y⟩,
    fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (e.symm_apply_apply x).symm ▸ hx⟩

private lemma isKSeqCompact_image_cle {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {K : ProperCone ℝ E} {C : Set E}
    (hC : K.IsKSeqCompact C) :
    (K.comap (e.symm : F →L[ℝ] E)).IsKSeqCompact (e '' C) := by
  refine ⟨hC.nonempty.image e, fun a' ha' ↦ ?_⟩
  classical
  choose a ha ha_eq using fun n ↦ ha' n
  obtain ⟨c, hc, x, hxC, φ, hφ, hconv⟩ := hC.2 a ha
  refine ⟨fun n ↦ e (c n), fun n ↦ ?_, e x, ⟨x, hxC, rfl⟩, φ, hφ, ?_⟩
  · rw [ProperCone.mem_comap, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]
    exact hc n
  · refine ((e.continuous.tendsto x).comp hconv).congr fun n ↦ ?_
    simp [map_sub, ha_eq]

private lemma image_convexHull_cle {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (B : Set E) :
    e '' convexHull ℝ B = convexHull ℝ (e '' B) := by
  simpa using (e.toLinearEquiv.toLinearMap.image_convexHull B)

private lemma cancel_via_cle {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {K : ProperCone ℝ E}
    {A B : Set E}
    (hres : e '' A ⊆ convexHull ℝ (e '' B) + (K.comap (e.symm : F →L[ℝ] E) : Set F)) :
    A ⊆ convexHull ℝ B + (K : Set E) := by
  intro a ha
  have hmem := hres ⟨a, ha, rfl⟩
  rw [← image_convexHull_cle, coe_comap_symm_eq_image, ← Set.image_add] at hmem
  obtain ⟨y, hy, hy_eq⟩ := hmem
  rwa [e.injective hy_eq] at hy

/-- **Finite-dimensional conic cancellation for polyhedral cones**: if `K` is a finitely generated
proper cone in a finite-dimensional real normed space `E`, `C` is `K`-sequentially compact, and
`A + C ⊆ C + B + K`, then `A ⊆ convexHull ℝ B + K`. -/
theorem radstrom_cancel_finiteDim_of_isPolyhedral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : ProperCone ℝ E} (hKfg : (K : PointedCone ℝ E).FG) {A B C : Set E}
    (hC : K.IsKSeqCompact C) (hsub : A + C ⊆ C + B + (K : Set E)) :
    A ⊆ convexHull ℝ B + (K : Set E) := by
  let e := finDimToEuclidean E
  let K' : ProperCone ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    K.comap (e.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)
  have hK'fg : (K' : PointedCone ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).FG := by
    classical
    obtain ⟨S, hS⟩ := hKfg
    refine ⟨S.image e, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro y hy
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      change e.symm (e s) ∈ (K : PointedCone ℝ E)
      rw [e.symm_apply_apply, ← hS]
      exact Submodule.subset_span hs
    · intro y hy
      have hyK : e.symm y ∈ (K : PointedCone ℝ E) := hy
      rw [← hS, Submodule.mem_span_finset] at hyK
      obtain ⟨c, _, hc⟩ := hyK
      have hy_eq : y = ∑ s ∈ S, c s • e s := by
        have := congrArg e hc
        rw [e.apply_symm_apply, map_sum] at this
        exact this.symm.trans (Finset.sum_congr rfl fun s _ ↦ e.map_smul (c s) s)
      rw [hy_eq]
      exact Submodule.sum_mem _ fun s hs ↦
        Submodule.smul_mem _ (c s) (Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem e hs)))
  have hsub' : e '' A + e '' C ⊆ e '' C + e '' B + (K' : Set _) := by
    rw [← Set.image_add, coe_comap_symm_eq_image, ← Set.image_add, ← Set.image_add]
    exact Set.image_mono hsub
  exact cancel_via_cle e (radstrom_cancel_fg_inner hK'fg (isKSeqCompact_image_cle e hC) hsub')

/-- **Finite-dimensional conic cancellation for bounded `K`-sequentially compact sets**: if `C`
is norm-bounded and `K`-sequentially compact in a finite-dimensional real normed space `E`, and
`A + C ⊆ C + B + K`, then `A ⊆ convexHull ℝ B + K`. -/
theorem radstrom_cancel_finiteDim_of_isBounded_isKSeqCompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : ProperCone ℝ E} {A B C : Set E}
    (hCbdd : Bornology.IsBounded C) (hC : K.IsKSeqCompact C)
    (hsub : A + C ⊆ C + B + (K : Set E)) :
    A ⊆ convexHull ℝ B + (K : Set E) := by
  let e := finDimToEuclidean E
  let K' : ProperCone ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    K.comap (e.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)
  have hCbdd' : Bornology.IsBounded (e '' C) :=
    (e : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))).lipschitzWith.isBounded_image hCbdd
  have hsub' : e '' A + e '' C ⊆ e '' C + e '' B + (K' : Set _) := by
    rw [← Set.image_add, coe_comap_symm_eq_image, ← Set.image_add, ← Set.image_add]
    exact Set.image_mono hsub
  exact cancel_via_cle e (radstrom_cancel_bdd_inner hCbdd' (isKSeqCompact_image_cle e hC) hsub')

/-- **General normed-space conic cancellation for `K`-closed convex hulls**: if `convexHull ℝ B` is
`K`-closed, `C` is `K`-bounded, and `A + C ⊆ C + B + K` in a real normed space `E`, then
`A ⊆ convexHull ℝ B + K`. -/
theorem radstrom_cancel_of_isKClosed_convexHull
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ProperCone ℝ E} {A B C : Set E}
    (hBcl : K.IsKClosed (convexHull ℝ B)) (hC : K.IsKBounded C)
    (hsub : A + C ⊆ C + B + (K : Set E)) :
    A ⊆ convexHull ℝ B + (K : Set E) := by
  intro a ha
  obtain ⟨⟨c₀, hc₀⟩, M, hMbdd, hCM⟩ := hC
  let D : Set E := convexHull ℝ B + (K : Set E)
  have hD_conv : Convex ℝ D := (convex_convexHull ℝ B).add K.convex
  have hD_closed : IsClosed D := hBcl.isClosed_add
  obtain ⟨_, ⟨c₁, _, b₀, hb₀, rfl⟩, k₀, hk₀, _⟩ :=
    Set.mem_add.mp (hsub (Set.add_mem_add ha hc₀))
  have hd₀ : b₀ + k₀ ∈ D := ⟨b₀, subset_convexHull ℝ B hb₀, k₀, hk₀, rfl⟩
  have hiter : ∀ n : ℕ, ∃ d ∈ D, ∃ c ∈ C, (n : ℝ) • a + c₀ = c + (n : ℝ) • d := by
    intro n
    induction n with
    | zero => exact ⟨b₀ + k₀, hd₀, c₀, hc₀, by simp⟩
    | succ n ih =>
      obtain ⟨d, hd, c, hc, hsum⟩ := ih
      obtain ⟨_, ⟨c', hc', b', hb', rfl⟩, k', hk', hcbk⟩ :=
        Set.mem_add.mp (hsub (Set.add_mem_add ha hc))
      let t : ℝ := (n : ℝ) / ((n : ℝ) + 1)
      let s : ℝ := 1 / ((n : ℝ) + 1)
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have ht : 0 ≤ t := by positivity
      have hs : 0 ≤ s := by positivity
      have hts : t + s = 1 := by
        dsimp [t, s]; rw [← add_div, div_self hn1_pos.ne']
      let d' : E := b' + k'
      have hd' : d' ∈ D := ⟨b', subset_convexHull ℝ B hb', k', hk', rfl⟩
      let d'' : E := t • d + s • d'
      have hd'' : d'' ∈ D := hD_conv hd hd' ht hs hts
      have hscale : ((n + 1 : ℕ) : ℝ) • d'' = (n : ℝ) • d + d' := by
        push_cast
        have ht_eq : ((n : ℝ) + 1) * t = (n : ℝ) := by
          dsimp [t]; have := hn1_pos.ne'; field_simp
        have hs_eq : ((n : ℝ) + 1) * s = 1 := by
          dsimp [s]; have := hn1_pos.ne'; field_simp
        dsimp [d'']
        rw [smul_add, smul_smul, smul_smul, ht_eq, hs_eq, one_smul]
      refine ⟨d'', hd'', c', hc', ?_⟩
      push_cast at hscale ⊢
      rw [add_smul, one_smul, hscale]
      have hcbk' : c' + b' + k' = a + c := hcbk
      calc ((n : ℝ) • a + a) + c₀ = a + ((n : ℝ) • a + c₀) := by abel
        _ = (a + c) + (n : ℝ) • d := by rw [hsum]; abel
        _ = (c' + b' + k') + (n : ℝ) • d := by rw [← hcbk']
        _ = c' + ((n : ℝ) • d + d') := by dsimp [d']; abel
  choose d_seq hd_seq c_seq hc_seq hsum_seq using hiter
  have hm_ex : ∀ n : ℕ, 1 ≤ n → ∃ d' ∈ D, ∃ m ∈ M, d' = a + (n : ℝ)⁻¹ • (c₀ - m) := by
    intro n hn
    obtain ⟨m, hm, k, hk, hcmk⟩ := Set.mem_add.mp (hCM (hc_seq n))
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hd'_mem : d_seq n + (n : ℝ)⁻¹ • k ∈ D := by
      have hmem : d_seq n + (n : ℝ)⁻¹ • k ∈ D + (K : Set E) :=
        ⟨d_seq n, hd_seq n, (n : ℝ)⁻¹ • k, K.smul_mem hk (inv_nonneg.mpr hn_pos.le), rfl⟩
      rwa [show D + (K : Set E) = D from ProperCone.add_cone_idem K (convexHull ℝ B)] at hmem
    refine ⟨d_seq n + (n : ℝ)⁻¹ • k, hd'_mem, m, hm, ?_⟩
    have hmul : (n : ℝ) • (d_seq n + (n : ℝ)⁻¹ • k) = (n : ℝ) • a + c₀ - m := by
      rw [smul_add, smul_inv_smul₀ hn_pos.ne']
      have h1 := hsum_seq n
      rw [← hcmk] at h1
      calc (n : ℝ) • d_seq n + k = (m + k + (n : ℝ) • d_seq n) - m := by abel
        _ = ((n : ℝ) • a + c₀) - m := by rw [← h1]
    calc d_seq n + (n : ℝ)⁻¹ • k
        = (n : ℝ)⁻¹ • ((n : ℝ) • (d_seq n + (n : ℝ)⁻¹ • k)) := by
            rw [inv_smul_smul₀ hn_pos.ne']
      _ = (n : ℝ)⁻¹ • ((n : ℝ) • a + (c₀ - m)) := by
            rw [hmul, add_sub_assoc]
      _ = a + (n : ℝ)⁻¹ • (c₀ - m) := by
            rw [smul_add, inv_smul_smul₀ hn_pos.ne']
  choose d'_seq hd'_seq m_seq hm_seq hd'_eq using fun n : ℕ ↦ hm_ex (n + 1) (Nat.succ_pos n)
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hMbdd
  have herr_lim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • (c₀ - m_seq n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * (‖c₀‖ + R)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [one_div] using h1.mul_const (‖c₀‖ + R)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    have hm_norm : ‖m_seq n‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (hm_seq n)
    have hsub_norm : ‖c₀ - m_seq n‖ ≤ ‖c₀‖ + R :=
      (norm_sub_le c₀ (m_seq n)).trans (add_le_add_right hm_norm ‖c₀‖)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hsub_norm (by positivity)
  have hd'_lim : Tendsto d'_seq atTop (𝓝 a) := by
    have hadd := tendsto_const_nhds (x := a) |>.add herr_lim
    rw [add_zero] at hadd
    exact hadd.congr fun n ↦ ((hd'_eq n).symm)
  exact hD_closed.mem_of_tendsto hd'_lim (Eventually.of_forall hd'_seq)

/-- **Finite-dimensional conic cancellation for compact `B`**: if `B` is compact in a
finite-dimensional real normed space `E`, `C` is `K`-bounded (in particular, `K`-sequentially
compact), and `A + C ⊆ C + B + K`, then `A ⊆ convexHull ℝ B + K`. -/
theorem radstrom_cancel_finiteDim_of_isCompact_B
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : ProperCone ℝ E} {A B C : Set E}
    (hB : IsCompact B) (hC : K.IsKBounded C) (hsub : A + C ⊆ C + B + (K : Set E)) :
    A ⊆ convexHull ℝ B + (K : Set E) := by
  by_cases hBne : B.Nonempty
  · exact radstrom_cancel_of_isKClosed_convexHull
      (ProperCone.IsKCompact.isKSeqCompact
        (hB.convexHull.isKCompact K hBne.convexHull)).isKClosed hC hsub
  · rw [Set.not_nonempty_iff_eq_empty] at hBne
    subst hBne
    obtain ⟨c₀, hc₀⟩ := hC.nonempty
    intro a ha
    have hmem := hsub (Set.add_mem_add ha hc₀)
    simp at hmem

end Papers.arxiv_2307_07185
