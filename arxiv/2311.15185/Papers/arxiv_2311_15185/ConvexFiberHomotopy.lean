module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bin Chen and Yu Han, "Contractibility of the solution sets for set optimization problems",
arXiv:2311.15185 (v1), https://arxiv.org/abs/2311.15185v1. Original paper copyright (c) 2023
Bin Chen and Yu Han, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2311_15185/README.md. -/

public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Homotopy.Contractible

import Mathlib.Tactic.Positivity

/-!
# Convex-Fiber Homotopy Contraction on Compact Metric Spaces

This module proves a self-contained Dugundji/Michael tent-function approximate-selection homotopy
theorem: if `D` is a nonempty compact convex subset of a real locally convex topological vector
space `E`, `Z` is a metric space, and `q : D → Z` is a continuous surjection whose fibers
`Subtype.val '' (q ⁻¹' {z}) ⊆ E` are convex for all `z : Z`, then `Z` admits an explicit continuous
contraction `H : C(Z × unitInterval, Z)` and is therefore a `ContractibleSpace`.

The proof proceeds in three steps:
1. For every `z_* : Z` and open neighborhood `U` of `z_*`, local convexity of `E` and compactness
   of `D` produce an open neighborhood `V ⊆ U` of `z_*` and an open convex thickening `W_E ⊆ E` of
   the fiber over `z_*` such that `q ⁻¹' V ⊆ Subtype.val ⁻¹' W_E ⊆ q ⁻¹' U`.
2. Compactness of `Z` yields finite `(1 / 2) ^ n`-nets and continuous metric tent-function
   approximate selections `g_n : Z → D` (`n ≥ 1`), anchored at a constant map `g_0`.
3. Linear interpolation between consecutive `g_k` and `g_{k + 1}` along `u(t) = t / (1 - t)` pushes
   forward under `q` to a continuous homotopy `H : Z × [0, 1] → Z` from a constant map to `id_Z`.

## Main declarations

- `Papers.arxiv_2311_15185.exists_contraction_of_convex_fibers`: existence of `z₀ : Z` and a
  continuous
  homotopy `H : C(Z × unitInterval, Z)` satisfying `H (z, 1) = z` and `H (z, 0) = z₀`.
- `Papers.arxiv_2311_15185.contractibleSpace_of_convex_fibers`: `ContractibleSpace Z` for any
  metric quotient
  of a nonempty compact convex subset of a real locally convex space with convex fibers.

## Source correspondence

- `PXSX` (`arXiv:2311.15185v1`): `Papers.arxiv_2311_15185.exists_contraction_of_convex_fibers`,
  `Papers.arxiv_2311_15185.contractibleSpace_of_convex_fibers`.

## Formalization Notes

None.-/

@[expose] public section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2311_15185

private lemma continuous_sum_aux {α β M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset β) {f : β → α → M}
    (hf : ∀ b ∈ s, Continuous (f b)) : Continuous (fun a ↦ ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert b s hbs ih =>
    simp_rw [Finset.sum_insert hbs]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

section TentHelpers

variable {Z : Type*} [MetricSpace Z]

/-- Metric tent weight `max 0 (r - dist z x)`. -/
private def tentWeight (r : ℝ) (x z : Z) : ℝ :=
  max 0 (r - dist z x)

private lemma tentWeight_nonneg (r : ℝ) (x z : Z) : 0 ≤ tentWeight r x z :=
  le_max_left 0 _

private lemma tentWeight_pos_iff {r : ℝ} {x z : Z} :
    0 < tentWeight r x z ↔ dist z x < r := by
  simp only [tentWeight, lt_max_iff, lt_irrefl, false_or, sub_pos]

private lemma continuous_tentWeight (r : ℝ) (x : Z) : Continuous (tentWeight r x) :=
  continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))

private lemma tentSum_pos {F : Finset Z} {r : ℝ} (hF : ∀ z : Z, ∃ x ∈ F, dist z x < r) (z : Z) :
    0 < ∑ x ∈ F, tentWeight r x z := by
  obtain ⟨x₀, hx₀F, hx₀⟩ := hF z
  exact Finset.sum_pos' (fun x _ ↦ tentWeight_nonneg r x z) ⟨x₀, hx₀F, tentWeight_pos_iff.mpr hx₀⟩

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Convex-set membership for a tent-weighted partition-of-unity combination. -/
private lemma tentComb_mem_convex {F : Finset Z} {r : ℝ}
    (hF : ∀ z : Z, ∃ x ∈ F, dist z x < r) (u : Z → E) {K : Set E} (hK : Convex ℝ K)
    (z : Z) (hu : ∀ x ∈ F, dist z x < r → u x ∈ K) :
    (∑ x ∈ F, (tentWeight r x z / ∑ y ∈ F, tentWeight r y z) • u x) ∈ K := by
  classical
  set S : ℝ := ∑ y ∈ F, tentWeight r y z
  have hS_pos : 0 < S := tentSum_pos hF z
  have hS_ne : S ≠ 0 := ne_of_gt hS_pos
  let F' : Finset Z := F.filter (fun x ↦ 0 < tentWeight r x z)
  have h_zero : ∀ x ∈ F, x ∉ F' → tentWeight r x z = 0 := by
    intro x hxF hxF'
    have hle : tentWeight r x z ≤ 0 := not_lt.mp fun hpos ↦ hxF' (Finset.mem_filter.mpr ⟨hxF, hpos⟩)
    exact le_antisymm hle (tentWeight_nonneg r x z)
  have hS_eq : ∑ x ∈ F', tentWeight r x z = S :=
    Finset.sum_subset (Finset.filter_subset _ F) h_zero
  have h_sum_eq :
      (∑ x ∈ F', (tentWeight r x z / S) • u x) = ∑ x ∈ F, (tentWeight r x z / S) • u x := by
    refine Finset.sum_subset (Finset.filter_subset _ F) fun x hxF hxF' ↦ ?_
    simp [h_zero x hxF hxF']
  rw [← h_sum_eq]
  refine hK.sum_mem (fun x _ ↦ div_nonneg (tentWeight_nonneg r x z) hS_pos.le) ?_ ?_
  · simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, hS_eq, mul_inv_cancel₀ hS_ne]
  · intro x hxF'
    obtain ⟨hxF, hpos⟩ := Finset.mem_filter.mp hxF'
    exact hu x hxF (tentWeight_pos_iff.mp hpos)

end TentHelpers

section RayInterp

variable {E Z : Type*} [AddCommGroup E] [Module ℝ E]

/-- Piecewise-linear ray interpolation `Ψ : Z × [0, ∞) → D` through a sequence `g : ℕ → Z → D`. -/
private noncomputable def rayInterp {D : Set E} (hD_conv : Convex ℝ D) (g : ℕ → Z → D)
    (p : Z × Ici (0 : ℝ)) : D :=
  ⟨(1 - (p.2.1 - (⌊p.2.1⌋₊ : ℝ))) • (g ⌊p.2.1⌋₊ p.1 : E) +
      (p.2.1 - (⌊p.2.1⌋₊ : ℝ)) • (g (⌊p.2.1⌋₊ + 1) p.1 : E), by
    have hs0 : 0 ≤ p.2.1 - (⌊p.2.1⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le p.2.2)
    have hs1 : 0 ≤ 1 - (p.2.1 - (⌊p.2.1⌋₊ : ℝ)) := by
      have hlt : p.2.1 < (⌊p.2.1⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one p.2.1
      linarith
    exact hD_conv (g ⌊p.2.1⌋₊ p.1).2 (g (⌊p.2.1⌋₊ + 1) p.1).2 hs1 hs0 (by ring)⟩

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [TopologicalSpace Z]

private lemma continuous_rayInterp {D : Set E} (hD_conv : Convex ℝ D) {g : ℕ → Z → D}
    (hg : ∀ n : ℕ, Continuous (g n)) : Continuous (rayInterp hD_conv g) := by
  let piece : ℕ → Z × Ici (0 : ℝ) → E := fun k p ↦
    (1 - (p.2.1 - (k : ℝ))) • (g k p.1 : E) + (p.2.1 - (k : ℝ)) • (g (k + 1) p.1 : E)
  have hpiece_cont : ∀ k : ℕ, Continuous (piece k) := by
    intro k
    have hu_cont : Continuous (fun p : Z × Ici (0 : ℝ) ↦ p.2.1 - (k : ℝ)) :=
      (continuous_subtype_val.comp continuous_snd).sub continuous_const
    exact ((continuous_const.sub hu_cont).smul
      (continuous_subtype_val.comp ((hg k).comp continuous_fst))).add
      (hu_cont.smul (continuous_subtype_val.comp ((hg (k + 1)).comp continuous_fst)))
  let glue : ℕ → Z × Ici (0 : ℝ) → E := fun k p ↦
    if p.2.1 ≤ ((k + 1 : ℕ) : ℝ) then piece k p else piece (k + 1) p
  have hglue_cont : ∀ k : ℕ, Continuous (glue k) := by
    intro k
    refine (hpiece_cont k).if_le (hpiece_cont (k + 1))
      (continuous_subtype_val.comp continuous_snd) continuous_const fun p hp ↦ ?_
    simp only [piece, hp, Nat.cast_add, Nat.cast_one]
    have h1 : (k : ℝ) + 1 - (k : ℝ) = 1 := by ring
    have h0 : (k : ℝ) + 1 - ((k : ℝ) + 1) = 0 := by ring
    rw [h1, sub_self, zero_smul, one_smul, zero_add, h0, sub_zero, one_smul, zero_smul, add_zero]
  have h_eq_glue : ∀ (k : ℕ) (p : Z × Ici (0 : ℝ)),
      (k : ℝ) ≤ p.2.1 → p.2.1 < ((k + 2 : ℕ) : ℝ) → (rayInterp hD_conv g p : E) = glue k p := by
    intro k p hk_le hk_lt
    by_cases hle : p.2.1 ≤ ((k + 1 : ℕ) : ℝ)
    · rcases lt_or_eq_of_le hle with hlt | heq
      · have hfl : ⌊p.2.1⌋₊ = k := (Nat.floor_eq_iff p.2.2).mpr
          ⟨hk_le, by simpa [Nat.cast_add, Nat.cast_one] using hlt⟩
        simp only [rayInterp, glue, hle, ↓reduceIte, piece, hfl]
      · have hfl : ⌊p.2.1⌋₊ = k + 1 := by rw [heq, Nat.floor_natCast]
        change (1 - (p.2.1 - (⌊p.2.1⌋₊ : ℝ))) • (g ⌊p.2.1⌋₊ p.1 : E) +
            (p.2.1 - (⌊p.2.1⌋₊ : ℝ)) • (g (⌊p.2.1⌋₊ + 1) p.1 : E) =
          if p.2.1 ≤ ((k + 1 : ℕ) : ℝ) then piece k p else piece (k + 1) p
        rw [hfl]
        simp only [piece, heq, Nat.cast_add, Nat.cast_one]
        have h1 : (k : ℝ) + 1 - (k : ℝ) = 1 := by ring
        have h0 : (k : ℝ) + 1 - ((k : ℝ) + 1) = 0 := by ring
        rw [h0, sub_zero, one_smul, zero_smul, add_zero, h1, sub_self, zero_smul, one_smul,
          zero_add, ite_self]
    · have hgt : ((k + 1 : ℕ) : ℝ) < p.2.1 := lt_of_not_ge hle
      have hfl : ⌊p.2.1⌋₊ = k + 1 := (Nat.floor_eq_iff p.2.2).mpr
        ⟨hgt.le, by
          have : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          rwa [← this]⟩
      simp only [rayInterp, glue, hle, ↓reduceIte, piece, hfl]
  refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun p₀ ↦ ?_) _
  by_cases hp₀ : p₀.2.1 < ((0 + 2 : ℕ) : ℝ)
  · have hO_open : IsOpen {p : Z × Ici (0 : ℝ) | p.2.1 < ((0 + 2 : ℕ) : ℝ)} :=
      isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
    refine (hglue_cont 0).continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [hO_open.mem_nhds hp₀] with p hp
    exact h_eq_glue 0 p (by exact_mod_cast p.2.2) hp
  · have h2 : (2 : ℝ) ≤ p₀.2.1 := by
      have : ((0 + 2 : ℕ) : ℝ) = 2 := by norm_num
      linarith [not_lt.mp hp₀]
    have hfl2 : 2 ≤ ⌊p₀.2.1⌋₊ := Nat.le_floor (by exact_mod_cast h2)
    let k : ℕ := ⌊p₀.2.1⌋₊ - 1
    have hk1 : k + 1 = ⌊p₀.2.1⌋₊ := Nat.sub_add_cancel (by omega)
    have hp₀_gt : (k : ℝ) < p₀.2.1 := by
      have hlt_k : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
      exact hlt_k.trans_le (hk1 ▸ Nat.floor_le p₀.2.2)
    have hp₀_lt : p₀.2.1 < ((k + 2 : ℕ) : ℝ) := by
      have hk2 : k + 2 = ⌊p₀.2.1⌋₊ + 1 := by omega
      rw [hk2, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one p₀.2.1
    have hO_open :
        IsOpen {p : Z × Ici (0 : ℝ) | (k : ℝ) < p.2.1 ∧ p.2.1 < ((k + 2 : ℕ) : ℝ)} :=
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    refine (hglue_cont k).continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [hO_open.mem_nhds ⟨hp₀_gt, hp₀_lt⟩] with p hp
    exact h_eq_glue k p hp.1.le hp.2

end RayInterp

section ApproxSelection

variable {E Z : Type*}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [MetricSpace Z]

/-- Existence of a continuous `r`-tent approximate selection `Z → D` for any `r > 0`. -/
private lemma exists_tent_approx_selection {D : Set E} (hD_compact : IsCompact D)
    (hD_conv : Convex ℝ D) {q : D → Z} (hq : Continuous q) (h_surj : Function.Surjective q)
    (u : Z → D) {r : ℝ} (hr : 0 < r) :
    ∃ g : Z → D, Continuous g ∧
      ∀ {K : Set E}, Convex ℝ K → ∀ z : Z,
        (∀ x : Z, dist z x < r → (u x : E) ∈ K) → (g z : E) ∈ K := by
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD_compact
  have : CompactSpace Z := isCompact_univ_iff.mp (h_surj.range_eq ▸ isCompact_range hq)
  have hcover : (univ : Set Z) ⊆ ⋃ x : Z, Metric.ball x r := fun z _ ↦
    mem_iUnion.mpr ⟨z, Metric.mem_ball_self hr⟩
  obtain ⟨F, hF_cover⟩ :=
    isCompact_univ.elim_finite_subcover (fun x : Z ↦ Metric.ball x r)
      (fun _ ↦ Metric.isOpen_ball) hcover
  have hF : ∀ z : Z, ∃ x ∈ F, dist z x < r := by
    intro z
    rcases mem_iUnion₂.mp (hF_cover (mem_univ z)) with ⟨x, hxF, hzx⟩
    exact ⟨x, hxF, Metric.mem_ball.mp hzx⟩
  let rawG : Z → E := fun z ↦
    ∑ x ∈ F, (tentWeight r x z / ∑ y ∈ F, tentWeight r y z) • (u x : E)
  have hrawG_mem : ∀ z : Z, rawG z ∈ D := fun z ↦
    tentComb_mem_convex hF (fun x ↦ (u x : E)) hD_conv z fun x _ _ ↦ (u x).2
  have hS_cont : Continuous (fun z : Z ↦ ∑ y ∈ F, tentWeight r y z) :=
    continuous_sum_aux F fun y _ ↦ continuous_tentWeight r y
  have hrawG_cont : Continuous rawG := by
    refine continuous_sum_aux F fun x _ ↦ ?_
    exact ((continuous_tentWeight r x).div hS_cont fun z ↦
      ne_of_gt (tentSum_pos hF z)).smul continuous_const
  refine ⟨fun z ↦ ⟨rawG z, hrawG_mem z⟩, hrawG_cont.subtype_mk hrawG_mem, ?_⟩
  intro K hK z hzK
  exact tentComb_mem_convex hF (fun x ↦ (u x : E)) hK z fun x _ hzx ↦ hzK x hzx

end ApproxSelection

section ConvexFiberHomotopy

variable {E Z : Type*}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
  [MetricSpace Z]

/-- Closed-map shrinking around a compact convex fiber in a locally convex space. -/
private lemma exists_convex_fiber_nhd {D : Set E} (hD_compact : IsCompact D) (hD_conv : Convex ℝ D)
    {q : D → Z} (hq : Continuous q) (h_surj : Function.Surjective q)
    (h_fib : ∀ z : Z, Convex ℝ (Subtype.val '' (q ⁻¹' {z})))
    (zStar : Z) {U : Set Z} (hU : IsOpen U) (hzU : zStar ∈ U) :
    ∃ (W_E : Set E) (V : Set Z), IsOpen V ∧ zStar ∈ V ∧ V ⊆ U ∧ Convex ℝ (D ∩ W_E) ∧
      (∀ d : D, q d ∈ V → (d : E) ∈ W_E) ∧ (∀ d : D, (d : E) ∈ W_E → q d ∈ U) := by
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD_compact
  let A : Set E := Subtype.val '' (q ⁻¹' {zStar})
  have hA_compact : IsCompact A :=
    ((isClosed_singleton.preimage hq).isCompact).image continuous_subtype_val
  obtain ⟨Ω, hΩ_open, hΩ_pre⟩ := isOpen_induced_iff.mp (hU.preimage hq)
  have hAΩ : A ⊆ Ω := by
    rintro _ ⟨d, hd, rfl⟩
    have hdU : d ∈ q ⁻¹' U := by
      simpa only [mem_preimage, mem_singleton_iff.mp hd] using hzU
    rwa [← hΩ_pre] at hdU
  obtain ⟨N₀, hN₀_mem, hAN₀⟩ := compact_open_separated_add_right hA_compact hΩ_open hAΩ
  obtain ⟨M, ⟨hM0, hM_open, hM_conv⟩, hMN₀⟩ :=
    (LocallyConvexSpace.convex_open_basis_zero ℝ E).mem_iff.mp hN₀_mem
  let W_E : Set E := A + M
  have hWE_open : IsOpen W_E := hM_open.add_left
  have hWE_conv : Convex ℝ W_E := (h_fib zStar).add hM_conv
  have hA_sub_WE : A ⊆ W_E := subset_add_left A hM0
  have hWE_sub_Ω : W_E ⊆ Ω := (add_subset_add_left hMN₀).trans hAN₀
  let W : Set D := Subtype.val ⁻¹' W_E
  have hW_open : IsOpen W := hWE_open.preimage continuous_subtype_val
  let V : Set Z := (q '' Wᶜ)ᶜ
  have hV_open : IsOpen V := ((hW_open.isClosed_compl.isCompact).image hq).isClosed.isOpen_compl
  have hzV : zStar ∈ V := by
    rintro ⟨d, hdW, hqd⟩
    exact hdW (hA_sub_WE ⟨d, hqd, rfl⟩)
  have hqV : ∀ d : D, q d ∈ V → (d : E) ∈ W_E := by
    intro d hdV
    by_contra hdW
    exact hdV ⟨d, hdW, rfl⟩
  have hWU : ∀ d : D, (d : E) ∈ W_E → q d ∈ U := by
    intro d hdWE
    have hdΩ : d ∈ Subtype.val ⁻¹' Ω := hWE_sub_Ω hdWE
    rwa [hΩ_pre] at hdΩ
  have hVU : V ⊆ U := by
    intro z hz
    obtain ⟨d, rfl⟩ := h_surj z
    exact hWU d (hqV d hz)
  exact ⟨W_E, V, hV_open, hzV, hVU, hD_conv.inter hWE_conv, hqV, hWU⟩

/-- If `D` is a nonempty compact convex subset of a real locally convex topological vector space
`E`, `Z` is a metric space, and `q : D → Z` is a continuous surjection whose fibers
`Subtype.val '' (q ⁻¹' {z})` are convex for every `z : Z`, then `Z` admits a continuous contraction
`H : C(Z × unitInterval, Z)` satisfying `H (z, 1) = z` and `H (z, 0) = z₀`. -/
theorem exists_contraction_of_convex_fibers {D : Set E} (hD_ne : D.Nonempty)
    (hD_compact : IsCompact D) (hD_conv : Convex ℝ D) {q : D → Z} (hq : Continuous q)
    (h_surj : Function.Surjective q) (h_fib : ∀ z : Z, Convex ℝ (Subtype.val '' (q ⁻¹' {z}))) :
    ∃ z₀ : Z, ∃ H : C(Z × unitInterval, Z), (∀ z : Z, H (z, 1) = z) ∧ (∀ z : Z, H (z, 0) = z₀) := by
  let d₀ : D := ⟨hD_ne.some, hD_ne.some_mem⟩
  let z₀ : Z := q d₀
  let u : Z → D := fun x ↦ (h_surj x).choose
  have hu : ∀ x : Z, q (u x) = x := fun x ↦ (h_surj x).choose_spec
  have hsel : ∀ n : ℕ, ∃ g : Z → D, Continuous g ∧
      ∀ {K : Set E}, Convex ℝ K → ∀ z : Z,
        (∀ x : Z, dist z x < (1 / 2 : ℝ) ^ (n + 1) → (u x : E) ∈ K) → (g z : E) ∈ K :=
    fun n ↦ exists_tent_approx_selection hD_compact hD_conv hq h_surj u (by positivity)
  let g : ℕ → Z → D := fun n ↦
    match n with
    | 0 => fun _ ↦ d₀
    | m + 1 => (hsel m).choose
  have hg_cont : ∀ n : ℕ, Continuous (g n) := by
    intro n
    cases n with
    | zero => exact continuous_const
    | succ m => exact (hsel m).choose_spec.1
  have hg_mem : ∀ {m : ℕ}, 1 ≤ m → ∀ {K : Set E}, Convex ℝ K → ∀ z : Z,
      (∀ x : Z, dist z x < (1 / 2 : ℝ) ^ m → (u x : E) ∈ K) → (g m z : E) ∈ K := by
    intro m hm K hK z hzK
    cases m with
    | zero => omega
    | succ k => exact (hsel k).choose_spec.2 hK z hzK
  let Ψ : Z × Ici (0 : ℝ) → D := rayInterp hD_conv g
  have hΨ_cont : Continuous Ψ := continuous_rayInterp hD_conv hg_cont
  let uMap : unitInterval → Ici (0 : ℝ) := fun t ↦
    ⟨(t : ℝ) / (1 - (t : ℝ)), div_nonneg t.2.1 (sub_nonneg.mpr t.2.2)⟩
  let rawH : Z × unitInterval → Z := fun p ↦
    if (p.2 : ℝ) < 1 then q (Ψ (p.1, uMap p.2)) else p.1
  have hrawH_cont : Continuous rawH := by
    refine continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
    by_cases ht₀ : (p₀.2 : ℝ) < 1
    · have hO_open : IsOpen {p : Z × unitInterval | (p.2 : ℝ) < 1} :=
        isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
      have hu_contAt : ContinuousAt uMap p₀.2 := by
        rw [ContinuousAt, nhds_induced (Subtype.val : Ici (0 : ℝ) → ℝ), tendsto_comap_iff]
        exact continuousAt_subtype_val.div (continuousAt_const.sub continuousAt_subtype_val)
          (ne_of_gt (sub_pos.mpr ht₀))
      have hcomp_contAt : ContinuousAt (fun p : Z × unitInterval ↦ q (Ψ (p.1, uMap p.2))) p₀ :=
        hq.continuousAt.comp (hΨ_cont.continuousAt.comp
          (continuousAt_fst.prodMk (hu_contAt.comp continuousAt_snd)))
      refine hcomp_contAt.congr_of_eventuallyEq ?_
      filter_upwards [hO_open.mem_nhds ht₀] with p hp
      simp only [rawH, hp, ↓reduceIte]
    · have ht₀_eq : (p₀.2 : ℝ) = 1 := le_antisymm p₀.2.2.2 (not_lt.mp ht₀)
      have hp₀_val : rawH p₀ = p₀.1 := by simp only [rawH, ht₀, ↓reduceIte]
      rw [ContinuousAt, hp₀_val, tendsto_def]
      intro U_nhd hU_nhd
      obtain ⟨U, hUU_nhd, hU_open, hzU⟩ := mem_nhds_iff.mp hU_nhd
      obtain ⟨W_E, V, hV_open, hzV, hVU, hDW_conv, hqV, hWU⟩ :=
        exists_convex_fiber_nhd hD_compact hD_conv hq h_surj h_fib p₀.1 hU_open hzU
      obtain ⟨δ, hδ_pos, hδV⟩ := Metric.isOpen_iff.mp hV_open p₀.1 hzV
      let ε : ℝ := δ / 2
      have hε_pos : 0 < ε := half_pos hδ_pos
      obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hε_pos (by norm_num : (1 / 2 : ℝ) < 1)
      let N : ℕ := max 1 N₀
      have hN1 : 1 ≤ N := le_max_left 1 N₀
      have hN_pow : (1 / 2 : ℝ) ^ N < ε :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right 1 N₀)).trans_lt hN₀
      let M_nhd : Set (Z × unitInterval) :=
        {p | p.1 ∈ Metric.ball p₀.1 ε ∧ (N : ℝ) / ((N : ℝ) + 1) < (p.2 : ℝ)}
      have hM_open : IsOpen M_nhd :=
        (Metric.isOpen_ball.preimage continuous_fst).inter
          (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))
      have hp₀_mem : p₀ ∈ M_nhd := by
        refine ⟨Metric.mem_ball_self hε_pos, ?_⟩
        rw [ht₀_eq, div_lt_one (by positivity)]
        exact lt_add_one (N : ℝ)
      filter_upwards [hM_open.mem_nhds hp₀_mem] with p ⟨hz_ball, ht_gt⟩
      apply hUU_nhd
      by_cases htp : (p.2 : ℝ) < 1
      · simp only [rawH, htp, ↓reduceIte]
        have hN_lt_u : (N : ℝ) < (uMap p.2).1 := by
          have h1 : (N : ℝ) < (p.2 : ℝ) * ((N : ℝ) + 1) :=
            (div_lt_iff₀ (by positivity)).mp ht_gt
          exact (lt_div_iff₀ (sub_pos.mpr htp)).mpr (by linarith)
        let k : ℕ := ⌊(uMap p.2).1⌋₊
        have hNk : N ≤ k := Nat.le_floor hN_lt_u.le
        have h_in_DW : ∀ m : ℕ, N ≤ m → (g m p.1 : E) ∈ D ∩ W_E := by
          intro m hmN
          refine hg_mem (hN1.trans hmN) hDW_conv p.1 fun x hzx ↦ ⟨(u x).2, hqV (u x) ?_⟩
          rw [hu x]
          apply hδV
          rw [Metric.mem_ball] at hz_ball ⊢
          have hm_pow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ N :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hmN
          have hzx_ε : dist p.1 x < ε := hzx.trans_le (hm_pow.trans hN_pow.le)
          calc dist x p₀.1
            _ ≤ dist x p.1 + dist p.1 p₀.1 := dist_triangle x p.1 p₀.1
            _ = dist p.1 x + dist p.1 p₀.1 := by rw [dist_comm x p.1]
            _ < ε + ε := add_lt_add hzx_ε hz_ball
            _ = δ := add_halves δ
        have hk_mem : (g k p.1 : E) ∈ D ∩ W_E := h_in_DW k hNk
        have hk1_mem : (g (k + 1) p.1 : E) ∈ D ∩ W_E := h_in_DW (k + 1) (hNk.trans (Nat.le_succ k))
        have hs0 : 0 ≤ (uMap p.2).1 - (k : ℝ) := sub_nonneg.mpr (Nat.floor_le (uMap p.2).2)
        have hs1 : 0 ≤ 1 - ((uMap p.2).1 - (k : ℝ)) := by
          have hlt : (uMap p.2).1 < (k : ℝ) + 1 := Nat.lt_floor_add_one (uMap p.2).1
          linarith
        have hΨ_mem : (Ψ (p.1, uMap p.2) : E) ∈ D ∩ W_E :=
          hDW_conv hk_mem hk1_mem hs1 hs0 (by ring)
        exact hWU (Ψ (p.1, uMap p.2)) hΨ_mem.2
      · simp only [rawH, htp, ↓reduceIte]
        apply hVU (hδV _)
        rw [Metric.mem_ball] at hz_ball ⊢
        exact hz_ball.trans (half_lt_self hδ_pos)
  refine ⟨z₀, ⟨rawH, hrawH_cont⟩, ?_, ?_⟩
  · intro z
    simp [ContinuousMap.coe_mk, rawH]
  · intro z
    have h0_lt : ((0 : unitInterval) : ℝ) < 1 := by norm_num
    have hu0 : uMap 0 = ⟨0, le_rfl⟩ := by
      ext
      simp [uMap]
    have hΨ0 : Ψ (z, ⟨0, le_rfl⟩) = d₀ := by
      ext
      simp [Ψ, rayInterp, g]
    simp only [ContinuousMap.coe_mk, rawH, h0_lt, ↓reduceIte, hu0, hΨ0, z₀]

/-- If `D` is a nonempty compact convex subset of a real locally convex topological vector space
`E`, `Z` is a metric space, and `q : D → Z` is a continuous surjection whose fibers
`Subtype.val '' (q ⁻¹' {z})` are convex for every `z : Z`, then `Z` is contractible. -/
theorem contractibleSpace_of_convex_fibers {D : Set E} (hD_ne : D.Nonempty)
    (hD_compact : IsCompact D) (hD_conv : Convex ℝ D) {q : D → Z} (hq : Continuous q)
    (h_surj : Function.Surjective q) (h_fib : ∀ z : Z, Convex ℝ (Subtype.val '' (q ⁻¹' {z}))) :
    ContractibleSpace Z := by
  obtain ⟨z₀, H, hH1, hH0⟩ :=
    exists_contraction_of_convex_fibers hD_ne hD_compact hD_conv hq h_surj h_fib
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨z₀, ⟨{
    toFun := fun p ↦ H (p.2, unitInterval.symm p.1)
    continuous_toFun :=
      H.continuous.comp (continuous_snd.prodMk (unitInterval.continuous_symm.comp continuous_fst))
    map_zero_left := fun z ↦ by simp [hH1]
    map_one_left := fun z ↦ by simp [hH0] }⟩⟩

end ConvexFiberHomotopy

end Papers.arxiv_2311_15185
