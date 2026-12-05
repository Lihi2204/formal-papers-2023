module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "Periodicity of joint co-tiles in $\mathbb{Z}^d$", arXiv:2301.11255,
   https://arxiv.org/abs/2301.11255 (Discrete Analysis 2024:13, DOI: 10.19086/da.125855).
   Original paper copyright (c) 2023 Tom Meyerovitch, Shrey Sanadhya, and Yaar Solomon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2301_11255.Defs
public import Papers.arxiv_2301_11255.PolynomialWeyl
public import Papers.arxiv_2301_11255.WeylAction

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Papers.arxiv_2301_11255.CountableAbelian

/-!
# Auxiliary Averages and Lattice Geometry for Prime-Torsion Lifting

Provides the non-equidistribution lemma for finite-range real functions modulo `1`, rank-`1`
lattice geometry and deconvolution helpers in `ℤ² × ZMod p`, symmetric Cesàro average lemmas,
and cyclic-quotient coordinates used in the prime-torsion lifting proof of Theorem 8.3 of Tom
Meyerovitch, Shrey Sanadhya, and Yaar Solomon,
*Periodicity of joint co-tiles in $\mathbb{Z}^d$* (`arXiv:2301.11255`, Discrete Analysis
2024:13).

## Source correspondence

Supports `main.tex` (`arXiv:2301.11255`), Section 8.4
(lines 1397–1411), `\label{thm:tiling_Z2_times_prime}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11255

open Set Function Filter
open scoped Pointwise Cardinal

/-! ### 1. Non-equidistribution of finite-range functions modulo `1` -/

section FiniteRangeNotEquidistributed

/-- A real-valued function on `ℤ^d` with finite range cannot be equidistributed modulo `1` on any
coset of a subgroup `Γ ≤ ℤ^d`. -/
theorem not_isEquidistributedOnCoset_of_finite_range {d : ℕ}
    {Γ : AddSubgroup (Fin d → ℤ)} (u : Fin d → ℤ)
    {f : (Fin d → ℤ) → ℝ} (hfin : (Set.range f).Finite) :
    ¬ IsEquidistributedOnCoset Γ u (fun x ↦ (f x : UnitAddCircle)) := by
  classical
  intro heq
  let g : (Fin d → ℤ) → ℝ := fun x ↦ Int.fract (f x)
  have hcast : ∀ x, (g x : UnitAddCircle) = (f x : UnitAddCircle) := fun x ↦
    QuotientAddGroup.eq_iff_sub_mem.mpr ⟨-⌊f x⌋, by
      dsimp only [g]; rw [zsmul_eq_mul, mul_one, Int.fract]; push_cast; ring⟩
  have heq' : IsEquidistributedOnCoset Γ u (fun x ↦ (g x : UnitAddCircle)) := by
    simpa only [hcast] using heq
  let S : Finset ℝ := hfin.toFinset.image Int.fract
  have hS_ne : S.Nonempty := ⟨Int.fract (f 0),
    Finset.mem_image.mpr ⟨f 0, hfin.mem_toFinset.mpr ⟨0, rfl⟩, rfl⟩⟩
  let M : ℝ := S.max' hS_ne
  have hM_lt : M < 1 := by
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (S.max'_mem hS_ne)
    dsimp only [M]; rw [← hr]; exact Int.fract_lt_one r
  have hM_nn : 0 ≤ M := by
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (S.max'_mem hS_ne)
    dsimp only [M]; rw [← hr]; exact Int.fract_nonneg r
  obtain ⟨w, _, hgt⟩ := exists_gt_one_sub_of_isEquidistributedOnCoset
    (fun w _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) heq'
    (ε := (1 - M) / 2) (by linarith) (by linarith)
  have hle : g w ≤ M := S.le_max' (g w) (Finset.mem_image.mpr
    ⟨f w, hfin.mem_toFinset.mpr ⟨w, rfl⟩, rfl⟩)
  linarith

end FiniteRangeNotEquidistributed

/-! ### 2. Rank-1 lattice geometry in `ℤ²`, deconvolution, and coset glueing -/

section LatticeHelpers

/-- Embeds an integer vector in `ℤ²` into `ℝ²`. -/
def intToRealVec (v : Fin 2 → ℤ) : Fin 2 → ℝ := fun i ↦ (v i : ℝ)

/-- Coordinate evaluation of `intToRealVec`. -/
@[simp] theorem intToRealVec_apply (v : Fin 2 → ℤ) (i : Fin 2) :
    intToRealVec v i = (v i : ℝ) := by rfl

/-- Unapplied definition of `intToRealVec`. -/
theorem intToRealVec_def : intToRealVec = fun v i ↦ (v i : ℝ) := by rfl

/-- `intToRealVec` vanishes if and only if the integer vector is zero. -/
theorem intToRealVec_eq_zero_iff (v : Fin 2 → ℤ) : intToRealVec v = 0 ↔ v = 0 :=
  ⟨fun h ↦ funext fun i ↦ Int.cast_injective (α := ℝ) (by simpa [intToRealVec] using congrFun h i),
   fun h ↦ by subst h; ext i; simp [intToRealVec]⟩

/-- The `ℝ`-linear span of the image of a subgroup `L ≤ ℤ²` in `ℝ²`. -/
def realSpan (L : AddSubgroup (Fin 2 → ℤ)) : Submodule ℝ (Fin 2 → ℝ) :=
  Submodule.span ℝ (intToRealVec '' (L : Set (Fin 2 → ℤ)))

/-- Unapplied definition of `realSpan`. -/
theorem realSpan_def :
    realSpan = fun L : AddSubgroup (Fin 2 → ℤ) ↦
      Submodule.span ℝ (intToRealVec '' (L : Set (Fin 2 → ℤ))) := by rfl

/-- Every element of `L ≤ ℤ²` embeds into `realSpan L`. -/
theorem mem_realSpan_of_mem {L : AddSubgroup (Fin 2 → ℤ)} {v : Fin 2 → ℤ} (hv : v ∈ L) :
    (fun i : Fin 2 ↦ (v i : ℝ)) ∈ realSpan L := by
  exact Submodule.subset_span ⟨v, hv, rfl⟩

private lemma intToRealVec_zsmul (c : ℤ) (v : Fin 2 → ℤ) :
    intToRealVec (c • v) = (c : ℝ) • intToRealVec v := by ext i; simp [intToRealVec]

private lemma linearIndependent_pair_of_det2_ne {u v : Fin 2 → ℤ}
    (hdet : u 0 * v 1 ≠ u 1 * v 0) : LinearIndependent ℤ ![u, v] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h0 := congrFun hc 0; have h1 := congrFun hc 1
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
  have hne : u 0 * v 1 - u 1 * v 0 ≠ 0 := sub_ne_zero.mpr hdet
  intro i; fin_cases i
  · change c 0 = 0
    exact (mul_eq_zero.mp (by linear_combination v 1 * h0 - v 0 * h1)).resolve_right hne
  · change c 1 = 0
    exact (mul_eq_zero.mp (by linear_combination u 0 * h1 - u 1 * h0)).resolve_right hne

/-- A rank-`1` subgroup of `ℤ²` contains a nonzero element. -/
theorem exists_ne_zero_of_rank_one {L : AddSubgroup (Fin 2 → ℤ)}
    (hL : Module.rank ℤ L = (1 : Cardinal)) : ∃ v ∈ L, v ≠ 0 := by
  by_contra h; push Not at h; have hbot : L = ⊥ := eq_bot_iff.mpr fun x hx ↦ h x hx
  subst hbot; rw [rank_subsingleton' ℤ (⊥ : AddSubgroup (Fin 2 → ℤ))] at hL; norm_cast at hL

private lemma intToRealVec_mem_span_singleton {u v : Fin 2 → ℤ} (hu : u ≠ 0)
    (hdet : u 0 * v 1 = u 1 * v 0) :
    intToRealVec v ∈ Submodule.span ℝ ({intToRealVec u} : Set (Fin 2 → ℝ)) := by
  rw [Submodule.mem_span_singleton]
  have hdetR : (u 0 : ℝ) * (v 1 : ℝ) = (u 1 : ℝ) * (v 0 : ℝ) := by exact_mod_cast hdet
  have h01 : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h; push Not at h; exact hu (by ext i; fin_cases i <;> [exact h.1; exact h.2])
  rcases h01 with hu0 | hu1
  · have hu0R : (u 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hu0
    refine ⟨(v 0 : ℝ) / (u 0 : ℝ), ?_⟩
    ext i; fin_cases i
    · change ((v 0 : ℝ) / (u 0 : ℝ)) * (u 0 : ℝ) = (v 0 : ℝ); field_simp [hu0R]
    · change ((v 0 : ℝ) / (u 0 : ℝ)) * (u 1 : ℝ) = (v 1 : ℝ); field_simp [hu0R]; linarith
  · have hu1R : (u 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hu1
    refine ⟨(v 1 : ℝ) / (u 1 : ℝ), ?_⟩
    ext i; fin_cases i
    · change ((v 1 : ℝ) / (u 1 : ℝ)) * (u 0 : ℝ) = (v 0 : ℝ); field_simp [hu1R]; linarith
    · change ((v 1 : ℝ) / (u 1 : ℝ)) * (u 1 : ℝ) = (v 1 : ℝ); field_simp [hu1R]

/-- The real span of a rank-`1` subgroup `L ≤ ℤ²` is spanned by any nonzero vector in `L`. -/
theorem realSpan_eq_span_singleton {L : AddSubgroup (Fin 2 → ℤ)}
    (hL : Module.rank ℤ L = (1 : Cardinal)) {u : Fin 2 → ℤ} (huL : u ∈ L) (hu0 : u ≠ 0) :
    realSpan L = Submodule.span ℝ ({intToRealVec u} : Set (Fin 2 → ℝ)) := by
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨v, hvL, hv⟩ ↦ hv ▸
    intToRealVec_mem_span_singleton hu0 ?_)
    (Submodule.span_le.mpr fun _ hx ↦ hx ▸ Submodule.subset_span ⟨u, huL, rfl⟩)
  by_contra hdet
  have hw : LinearIndependent ℤ (![⟨u, huL⟩, ⟨v, hvL⟩] : Fin 2 → L) :=
    Fintype.linearIndependent_iff.mpr fun c hc i ↦
      Fintype.linearIndependent_iff.mp (linearIndependent_pair_of_det2_ne hdet) c
        (by simpa [Fin.sum_univ_two] using congrArg Subtype.val hc) i
  have hle : (2 : Cardinal) ≤ Module.rank ℤ L := by
    simpa [Cardinal.mk_fintype] using hw.cardinal_le_rank
  rw [hL] at hle; norm_cast at hle

/-- The real span of a rank-`1` subgroup of `ℤ²` has `ℝ`-dimension `1`. -/
theorem finrank_realSpan_eq_one {L : AddSubgroup (Fin 2 → ℤ)}
    (hL : Module.rank ℤ L = (1 : Cardinal)) : Module.finrank ℝ (realSpan L) = 1 := by
  obtain ⟨u, huL, hu0⟩ := exists_ne_zero_of_rank_one hL
  rw [realSpan_eq_span_singleton hL huL hu0]
  exact finrank_span_singleton (mt (intToRealVec_eq_zero_iff u).mp hu0)

/-- The real span of a rank-`1` subgroup of `ℤ²` is a proper subspace of `ℝ²`. -/
theorem realSpan_ne_top_of_rank_one {L : AddSubgroup (Fin 2 → ℤ)}
    (hL : Module.rank ℤ L = (1 : Cardinal)) : realSpan L ≠ ⊤ := fun htop ↦ by
  have h1 := finrank_realSpan_eq_one hL
  rw [htop, finrank_top, Module.finrank_fin_fun] at h1; omega

/-- The cyclic subgroup generated by a nonzero vector in `ℤ²` has `ℤ`-rank `1`. -/
theorem rank_zmultiples_eq_one {v : Fin 2 → ℤ} (hv : v ≠ 0) :
    Module.rank ℤ (AddSubgroup.zmultiples v) = (1 : Cardinal) := by
  rw [show AddSubgroup.zmultiples v =
      AddSubgroup.closure (Set.range fun _ : Fin 1 ↦ ((1 : ℕ) : ℤ) • v) by
    ext x; simp [AddSubgroup.mem_zmultiples_iff, AddSubgroup.mem_closure_singleton]]
  exact rank_closure_smul_eq_of_linearIndependent Nat.one_ne_zero <|
    Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      fin_cases i; rw [Fin.sum_univ_one] at hc; exact (smul_eq_zero.mp hc).resolve_right hv

/-- The join of two rank-`1` subgroups of `ℤ²` with distinct real spans has finite index. -/
theorem finiteIndex_sup_of_realSpan_ne {L₁ L₂ : AddSubgroup (Fin 2 → ℤ)}
    (hL₁ : Module.rank ℤ L₁ = (1 : Cardinal)) (hL₂ : Module.rank ℤ L₂ = (1 : Cardinal))
    (hne : realSpan L₁ ≠ realSpan L₂) : (L₁ ⊔ L₂ : AddSubgroup (Fin 2 → ℤ)).FiniteIndex := by
  obtain ⟨u, huL, hu0⟩ := exists_ne_zero_of_rank_one hL₁
  obtain ⟨v, hvL, hv0⟩ := exists_ne_zero_of_rank_one hL₂
  have hdet : u 0 * v 1 ≠ u 1 * v 0 := fun hdet ↦ hne <| by
    rw [realSpan_eq_span_singleton hL₁ huL hu0, realSpan_eq_span_singleton hL₂ hvL hv0]
    exact le_antisymm (Submodule.span_le.mpr fun _ h ↦ h ▸ intToRealVec_mem_span_singleton hv0
        (by linarith))
      (Submodule.span_le.mpr fun _ h ↦ h ▸ intToRealVec_mem_span_singleton hu0 hdet)
  rw [finiteIndex_iff_le_rank]
  have hw : LinearIndependent ℤ (![⟨u, AddSubgroup.mem_sup_left huL⟩,
      ⟨v, AddSubgroup.mem_sup_right hvL⟩] : Fin 2 → (L₁ ⊔ L₂ : AddSubgroup (Fin 2 → ℤ))) :=
    Fintype.linearIndependent_iff.mpr fun c hc i ↦
      Fintype.linearIndependent_iff.mp (linearIndependent_pair_of_det2_ne hdet) c
        (by simpa [Fin.sum_univ_two] using congrArg Subtype.val hc) i
  simpa [Cardinal.mk_fintype] using hw.cardinal_le_rank

/-- Nested rank-`1` subgroups of `ℤ²` share the same real span. -/
theorem realSpan_eq_of_le_of_rank_one {L₁ L₂ : AddSubgroup (Fin 2 → ℤ)}
    (hle : L₁ ≤ L₂) (hL₁ : Module.rank ℤ L₁ = (1 : Cardinal))
    (hL₂ : Module.rank ℤ L₂ = (1 : Cardinal)) : realSpan L₁ = realSpan L₂ := by
  obtain ⟨u, huL₁, hu0⟩ := exists_ne_zero_of_rank_one hL₁
  rw [realSpan_eq_span_singleton hL₁ huL₁ hu0, realSpan_eq_span_singleton hL₂ (hle huL₁) hu0]

/-- A nonempty finite intersection of rank-`1` subgroups of `ℤ²` with common real span `V` again
has rank `1` and real span `V`. -/
theorem rank_biInf_eq_one {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {L : ι → AddSubgroup (Fin 2 → ℤ)} {V : Submodule ℝ (Fin 2 → ℝ)}
    (hrank : ∀ t ∈ s, Module.rank ℤ (L t) = (1 : Cardinal))
    (hspan : ∀ t ∈ s, realSpan (L t) = V) :
    Module.rank ℤ (⨅ t ∈ s, L t : AddSubgroup (Fin 2 → ℤ)) = (1 : Cardinal) ∧
      realSpan (⨅ t ∈ s, L t : AddSubgroup (Fin 2 → ℤ)) = V := by
  classical
  have hpair : ∀ {A B : AddSubgroup (Fin 2 → ℤ)}, Module.rank ℤ A = (1 : Cardinal) →
      Module.rank ℤ B = (1 : Cardinal) → realSpan A = realSpan B →
      Module.rank ℤ (A ⊓ B : AddSubgroup (Fin 2 → ℤ)) = (1 : Cardinal) := fun {A B} hA hB heq ↦ by
    have hle : Module.rank ℤ (A ⊓ B : AddSubgroup (Fin 2 → ℤ)) ≤ (1 : Cardinal) :=
      (Submodule.rank_mono (show (A ⊓ B).toIntSubmodule ≤ A.toIntSubmodule from
        fun _ h ↦ h.1)).trans_eq hA
    have hnot : ¬ (A ⊔ B : AddSubgroup (Fin 2 → ℤ)).FiniteIndex := fun hfin ↦ by
      have _ : (A ⊔ B).FiniteIndex := hfin
      have hsub : realSpan (A ⊔ B) ≤ realSpan A := Submodule.span_le.mpr fun _ ⟨_, hw, hx⟩ ↦ by
        obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hw
        rw [← hx, show intToRealVec (a + b) = intToRealVec a + intToRealVec b by
          ext i; simp [intToRealVec]]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨a, ha, rfl⟩)
          (heq ▸ Submodule.subset_span ⟨b, hb, rfl⟩)
      have htop : realSpan (A ⊔ B) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
        have he : ∀ j : Fin 2, Pi.single j (1 : ℝ) ∈ realSpan (A ⊔ B) := fun j ↦ by
          have hs : intToRealVec (((A ⊔ B).index : ℤ) • Pi.single j (1 : ℤ)) ∈
              realSpan (A ⊔ B) :=
            Submodule.subset_span ⟨_, by
              rw [natCast_zsmul]; exact AddSubgroup.nsmul_index_mem _ _, rfl⟩
          rw [intToRealVec_zsmul] at hs
          have hpos : (((A ⊔ B).index : ℤ) : ℝ) ≠ 0 := by exact_mod_cast AddSubgroup.index_ne_zero
          have hsm := Submodule.smul_mem _ ((((A ⊔ B).index : ℤ) : ℝ)⁻¹) hs
          rw [smul_smul, inv_mul_cancel₀ hpos, one_smul] at hsm
          rwa [show intToRealVec (Pi.single j (1 : ℤ)) = Pi.single j (1 : ℝ) by
            ext i; fin_cases i <;> fin_cases j <;> simp [intToRealVec]] at hsm
        rw [show x = x 0 • Pi.single 0 (1 : ℝ) + x 1 • Pi.single 1 (1 : ℝ) by
          ext i; fin_cases i <;> simp]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (he 0)) (Submodule.smul_mem _ _ (he 1))
      have hA_top : realSpan A = ⊤ := top_unique (htop ▸ hsub)
      exact realSpan_ne_top_of_rank_one hA hA_top
    have hge := (rank_inf_ge_pred_or_sup_finiteIndex (d := 2) (by simpa using hA.ge)
      (by simpa using hB.ge)).resolve_right hnot
    exact le_antisymm hle (by simpa using hge)
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · have heq : (⨅ t ∈ insert a (∅ : Finset ι), L t) = L a := by simp
      rw [heq]
      exact ⟨hrank a (Finset.mem_singleton_self a), hspan a (Finset.mem_singleton_self a)⟩
    · have ⟨hr_s, hsp_s⟩ := ih hs_ne (fun t ht ↦ hrank t (Finset.mem_insert_of_mem ht))
        (fun t ht ↦ hspan t (Finset.mem_insert_of_mem ht))
      rw [Finset.iInf_insert]
      have hra := hrank a (Finset.mem_insert_self a s)
      have hspa := hspan a (Finset.mem_insert_self a s)
      have hinf_r := hpair hra hr_s (hspa.trans hsp_s.symm)
      exact ⟨hinf_r, (realSpan_eq_of_le_of_rank_one inf_le_left hinf_r hra).trans hspa⟩

/-- A `Prop`-indexed infimum of finite-index subgroups has finite index. -/
theorem finiteIndex_iInf_prop {G : Type*} [AddCommGroup G] {P : Prop}
    {H : P → AddSubgroup G} (h : ∀ hp : P, (H hp).FiniteIndex) :
    (⨅ hp : P, H hp).FiniteIndex := by
  by_cases hp : P
  · simpa [hp] using h hp
  · simp only [hp, not_false_eq_true, iInf_neg]; infer_instance

/-- Glues cosetwise `k`-periodicity across the finitely many `Λ₁`-subcosets of a `Λ₂`-coset. -/
theorem exists_finiteIndex_of_per_subcoset {k : ℕ} {G ι α : Type*} [AddCommGroup G]
    {Λ₁ Λ₂ : AddSubgroup G} (hΛ₁ : Λ₁.FiniteIndex) (u : G) {g : ι → G → α}
    (hstep : ∀ w : G, w - u ∈ Λ₂ → ∃ Γw : AddSubgroup G, Γw ≤ Λ₁ ∧ Γw.FiniteIndex ∧
      ∀ (s : ι) (z : G), z - w ∈ Λ₁ → IsKPeriodicOnCoset k Γw z (g s)) :
    ∃ Γ : AddSubgroup G, Γ ≤ Λ₁ ∧ Γ.FiniteIndex ∧
      ∀ (s : ι) (z : G), z - u ∈ Λ₂ → IsKPeriodicOnCoset k Γ z (g s) := by
  classical
  have _ : Finite (G ⧸ Λ₁) := AddSubgroup.finiteIndex_iff_finite_quotient.mp hΛ₁
  let _ : Fintype (G ⧸ Λ₁) := Fintype.ofFinite (G ⧸ Λ₁)
  let goodQ : Finset (G ⧸ Λ₁) := Finset.univ.filter fun q ↦
    ∃ w : G, w - u ∈ Λ₂ ∧ QuotientAddGroup.mk w = q
  let rep : {q // q ∈ goodQ} → G := fun q ↦ (Finset.mem_filter.mp q.2).2.choose
  have hrep : ∀ q : {q // q ∈ goodQ}, rep q - u ∈ Λ₂ ∧ QuotientAddGroup.mk (rep q) = q.1 :=
    fun q ↦ (Finset.mem_filter.mp q.2).2.choose_spec
  choose Γq _ hΓq_fin hΓq_per using fun q : {q // q ∈ goodQ} ↦ hstep (rep q) (hrep q).1
  let Γ : AddSubgroup G := Λ₁ ⊓ ⨅ q : {q // q ∈ goodQ}, Γq q
  have hΓ_fin : Γ.FiniteIndex := by
    have _ : Λ₁.FiniteIndex := hΛ₁
    have _ : (⨅ q : {q // q ∈ goodQ}, Γq q).FiniteIndex := AddSubgroup.finiteIndex_iInf hΓq_fin
    exact inferInstance
  refine ⟨Γ, inf_le_left, hΓ_fin, fun s z hzu ↦ ?_⟩
  let q : G ⧸ Λ₁ := QuotientAddGroup.mk z
  have hq : q ∈ goodQ := Finset.mem_filter.mpr ⟨Finset.mem_univ q, z, hzu, rfl⟩
  have hz_rep : z - rep ⟨q, hq⟩ ∈ Λ₁ := QuotientAddGroup.eq_iff_sub_mem.mp (hrep ⟨q, hq⟩).2.symm
  obtain ⟨L, _, hrank, hLper⟩ := isKPeriodicOnCoset_iff.mp (hΓq_per ⟨q, hq⟩ s z hz_rep)
  refine isKPeriodicOnCoset_iff.mpr ⟨L ⊓ Γ, inf_le_right,
    by rw [rank_inf_finiteIndex L hΓ_fin]; exact hrank, fun x hx l hl ↦
      hLper x ((AddSubgroup.mem_iInf.mp hx.2) ⟨q, hq⟩) l hl.1⟩

/-- Recovers `φ` from its convolution `ψ = 1_{F₀} * φ` on `ZMod p` via a convolutional inverse. -/
theorem deconv_zmod_prime {p : ℕ} [NeZero p] {F₀ : Finset (ZMod p)}
    {g_inv : ZMod p → ℚ} (hg_inv : finsetIndConv F₀ g_inv = Pi.single 0 1)
    {R : Type*} [CommRing R] [Algebra ℚ R] {φ ψ : ZMod p → R}
    (hconv : ∀ t : ZMod p, ∑ f ∈ F₀, φ (t - f) = ψ t) (s : ZMod p) :
    φ s = ∑ t : ZMod p, algebraMap ℚ R (g_inv (s - t)) * ψ t := by
  simp_rw [← hconv, Finset.mul_sum]; rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun f _ ↦
    Fintype.sum_equiv (Equiv.subRight f)
      (fun t ↦ algebraMap ℚ R (g_inv (s - t)) * φ (t - f))
      (fun u ↦ algebraMap ℚ R (g_inv ((s - u) - f)) * φ u)
      fun t ↦ by dsimp [Equiv.subRight]; congr 3; ring,
    Finset.sum_comm]
  have hinner : ∀ u : ZMod p, ∑ f ∈ F₀, algebraMap ℚ R (g_inv ((s - u) - f)) * φ u =
      algebraMap ℚ R (finsetIndConv F₀ g_inv (s - u)) * φ u := fun u ↦ by
    rw [← Finset.sum_mul, finsetIndConv_apply, map_sum]
  simp_rw [hinner, hg_inv]
  rw [Finset.sum_eq_single s
    (fun u _ hus ↦ by simp [Pi.single_eq_of_ne (sub_ne_zero.mpr hus.symm)])
    (fun hm ↦ (hm (Finset.mem_univ s)).elim)]; simp

end LatticeHelpers

/-! ### 3. Symmetric Cesàro averages and cyclic quotients -/

section SymAvg

/-- Symmetric Cesàro average `(2N + 1)⁻¹ ∑_{n = -N}^N f n` on `ℤ`. -/
noncomputable def symAvg (N : ℕ) (f : ℤ → ℝ) : ℝ :=
  ((2 * N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n

/-- Unapplied definition of `symAvg`. -/
theorem symAvg_def : symAvg = fun N f ↦
    ((2 * N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n := by rfl

/-- The symmetric Cesàro average of a constant function equals the constant. -/
theorem symAvg_const (N : ℕ) (c : ℝ) : symAvg N (fun _ ↦ c) = c := by
  have hcard : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by rw [Int.card_Icc]; omega
  rw [symAvg, Finset.sum_const, hcard, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- Additivity of symmetric Cesàro averages. -/
theorem symAvg_add (N : ℕ) (f g : ℤ → ℝ) :
    symAvg N (fun n ↦ f n + g n) = symAvg N f + symAvg N g := by
  simp only [symAvg, Finset.sum_add_distrib, mul_add]

/-- Subtractivity of symmetric Cesàro averages. -/
theorem symAvg_sub (N : ℕ) (f g : ℤ → ℝ) :
    symAvg N (fun n ↦ f n - g n) = symAvg N f - symAvg N g := by
  simp only [symAvg, Finset.sum_sub_distrib, mul_sub]

/-- Finite-sum linearity of symmetric Cesàro averages. -/
theorem symAvg_sum {ι : Type*} (s : Finset ι) (N : ℕ) (f : ι → ℤ → ℝ) :
    symAvg N (fun n ↦ ∑ i ∈ s, f i n) = ∑ i ∈ s, symAvg N (f i) := by
  simp only [symAvg, Finset.mul_sum]; rw [Finset.sum_comm]

/-- Nonnegativity of symmetric Cesàro averages. -/
theorem symAvg_nonneg {N : ℕ} {f : ℤ → ℝ} (hf : ∀ n : ℤ, 0 ≤ f n) : 0 ≤ symAvg N f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ hf n)

/-- Monotonicity of symmetric Cesàro averages. -/
theorem symAvg_mono {N : ℕ} {f g : ℤ → ℝ} (hfg : ∀ n : ℤ, f n ≤ g n) :
    symAvg N f ≤ symAvg N g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hfg n) (by positivity)

/-- Interval preservation for symmetric Cesàro averages. -/
theorem symAvg_mem_Icc {N : ℕ} {f : ℤ → ℝ} {a b : ℝ} (hf : ∀ n : ℤ, a ≤ f n ∧ f n ≤ b) :
    symAvg N f ∈ Set.Icc a b :=
  ⟨by simpa only [symAvg_const] using symAvg_mono (N := N) fun n ↦ (hf n).1,
   by simpa only [symAvg_const] using symAvg_mono (N := N) fun n ↦ (hf n).2⟩

/-- If a sequence of symmetric Cesàro averages of `f` tends to `0`, then `f n < 1` for some `n`. -/
theorem exists_lt_one_of_tendsto_symAvg_zero {M : ℕ → ℕ} {f : ℤ → ℝ}
    (hlim : Tendsto (fun r ↦ symAvg (M r) f) atTop (nhds 0)) : ∃ n : ℤ, f n < 1 := by
  obtain ⟨r, hr⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  have hlt1 : symAvg (M r) f < 1 := by
    have := hr r le_rfl; rw [Real.dist_eq, sub_zero] at this; exact (le_abs_self _).trans_lt this
  by_contra hall; push Not at hall
  linarith [show (1 : ℝ) ≤ symAvg (M r) f by
    simpa only [symAvg_const] using symAvg_mono (N := M r) hall]

/-- Shift invariance of symmetric Cesàro average limits for bounded functions on `ℤ`. -/
theorem tendsto_symAvg_shift {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {f : ℤ → ℝ} {L M : ℝ}
    (hM : ∀ n : ℤ, |f n| ≤ M) (hlim : Tendsto (fun r ↦ symAvg (N r) f) atTop (nhds L)) (t : ℤ) :
    Tendsto (fun r ↦ symAvg (N r) (fun n ↦ f (n + t))) atTop (nhds L) := by
  have hden : Tendsto (fun r ↦ ((2 * N r + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp <| (tendsto_add_atTop_nat 1).comp <|
      (tendsto_atTop_mono (fun n ↦ by omega : ∀ n, n ≤ 2 * n) tendsto_id).comp hN
  have h0 : Tendsto (fun r ↦ (2 * M) / ((2 * N r + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := 2 * M)).mul (tendsto_inv_atTop_zero.comp hden)
  have hstep : ∀ g : ℤ → ℝ, (∀ n, |g n| ≤ M) →
      Tendsto (fun r ↦ symAvg (N r) (fun n ↦ g (n + 1)) - symAvg (N r) g) atTop (nhds 0) :=
    fun g hg ↦ squeeze_zero_norm' (Eventually.of_forall fun r ↦ by
      rw [Real.norm_eq_abs]
      have hpos : (0 : ℝ) < ((2 * N r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hshift : (∑ n ∈ Finset.Icc (-(N r : ℤ)) (N r : ℤ), g (n + 1)) =
          ∑ m ∈ Finset.Icc (-(N r : ℤ) + 1) ((N r : ℤ) + 1), g m :=
        Finset.sum_bij (fun n _ ↦ n + 1)
          (fun n hn ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hn).1; omega,
            by have := (Finset.mem_Icc.mp hn).2; omega⟩) (fun _ _ _ _ h ↦ by omega)
          (fun m hm ↦ ⟨m - 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hm).1; omega,
            by have := (Finset.mem_Icc.mp hm).2; omega⟩, by omega⟩) (fun _ _ ↦ rfl)
      have htele : (∑ n ∈ Finset.Icc (-(N r : ℤ)) (N r : ℤ), g (n + 1)) -
          (∑ n ∈ Finset.Icc (-(N r : ℤ)) (N r : ℤ), g n) =
          g ((N r : ℤ) + 1) - g (-(N r : ℤ)) := by
        rw [hshift, show Finset.Icc (-(N r : ℤ) + 1) ((N r : ℤ) + 1) =
            insert ((N r : ℤ) + 1) (Finset.Icc (-(N r : ℤ) + 1) (N r : ℤ)) by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          show Finset.Icc (-(N r : ℤ)) (N r : ℤ) =
            insert (-(N r : ℤ)) (Finset.Icc (-(N r : ℤ) + 1) (N r : ℤ)) by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
      rw [symAvg, symAvg, ← mul_sub, htele, abs_mul, abs_of_pos (inv_pos.mpr hpos),
        div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [abs_sub (g ((N r : ℤ) + 1)) (g (-(N r : ℤ))),
        hg ((N r : ℤ) + 1), hg (-(N r : ℤ))]) h0
  induction t using Int.induction_on with
  | zero => simpa using hlim
  | succ k ih =>
    simpa [show ∀ n : ℤ, n + 1 + (k : ℤ) = n + ((k : ℤ) + 1) by intro; omega] using
      (hstep (fun n ↦ f (n + k)) fun n ↦ hM (n + k)).add ih
  | pred k ih =>
    have hd' : Tendsto (fun r ↦ symAvg (N r) (fun n ↦ f (n + -(k : ℤ))) -
        symAvg (N r) (fun n ↦ f (n + (-(k : ℤ) - 1)))) atTop (nhds 0) := by
      simpa [show ∀ n : ℤ, n + 1 + (-(k : ℤ) - 1) = n + -(k : ℤ) by intro; omega] using
        hstep (fun n ↦ f (n + (-(k : ℤ) - 1))) fun n ↦ hM _
    simpa using ih.sub hd'

/-- Zero-density transfer along an injective affine progression of bounded window ratio. -/
theorem tendsto_symAvg_affine_zero {N K : ℕ → ℕ} {f : ℤ → ℝ}
    (hf0 : ∀ n : ℤ, 0 ≤ f n) (hlim : Tendsto (fun r ↦ symAvg (N r) f) atTop (nhds 0))
    (sh c : ℤ) (hc : c ≠ 0)
    (hfit : ∀ᶠ r in atTop, ∀ n : ℤ, -(K r : ℤ) ≤ n → n ≤ (K r : ℤ) →
      -(N r : ℤ) ≤ sh + n * c ∧ sh + n * c ≤ (N r : ℤ))
    (hratio : ∃ C : ℝ, ∀ᶠ r in atTop, ((2 * N r + 1 : ℕ) : ℝ) ≤ C * ((2 * K r + 1 : ℕ) : ℝ)) :
    Tendsto (fun r ↦ symAvg (K r) (fun n ↦ f (sh + n * c))) atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := hratio
  refine squeeze_zero' (Eventually.of_forall fun r ↦ symAvg_nonneg fun n ↦ hf0 _) ?_
    (by simpa using (tendsto_const_nhds (x := C)).mul hlim)
  filter_upwards [hfit, hC] with r hfr hCr
  have hKr_pos : (0 : ℝ) < ((2 * K r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr_pos : (0 : ℝ) < ((2 * N r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_le : (∑ n ∈ Finset.Icc (-(K r : ℤ)) (K r : ℤ), f (sh + n * c)) ≤
      ∑ m ∈ Finset.Icc (-(N r : ℤ)) (N r : ℤ), f m := by
    rw [← Finset.sum_image (s := Finset.Icc (-(K r : ℤ)) (K r : ℤ)) (g := fun n ↦ sh + n * c)
      (f := f) fun _ _ _ _ h ↦ mul_right_cancel₀ hc (add_left_cancel h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun m _ _ ↦ hf0 m)
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_Icc.mpr (hfr n (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2)
  have hinv : ((2 * K r + 1 : ℕ) : ℝ)⁻¹ ≤ C * ((2 * N r + 1 : ℕ) : ℝ)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀' hKr_pos]
    have h1 := mul_le_mul_of_nonneg_left hCr (inv_nonneg.mpr hNr_pos.le)
    rw [inv_mul_cancel₀ hNr_pos.ne'] at h1; linarith
  rw [symAvg, symAvg]
  calc ((2 * K r + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (-(K r : ℤ)) (K r : ℤ), f (sh + n * c)
      ≤ ((2 * K r + 1 : ℕ) : ℝ)⁻¹ * ∑ m ∈ Finset.Icc (-(N r : ℤ)) (N r : ℤ), f m :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ (C * ((2 * N r + 1 : ℕ) : ℝ)⁻¹) * ∑ m ∈ Finset.Icc (-(N r : ℤ)) (N r : ℤ), f m :=
        mul_le_mul_of_nonneg_right hinv (Finset.sum_nonneg fun m _ ↦ hf0 m)
    _ = C * (((2 * N r + 1 : ℕ) : ℝ)⁻¹ * ∑ m ∈ Finset.Icc (-(N r : ℤ)) (N r : ℤ), f m) := by ring

/-- Assembles zero symmetric Cesàro averages across all `D₀` residue classes modulo `D₀`. -/
theorem tendsto_symAvg_of_residue_classes {D₀ : ℕ} (hD₀ : 1 ≤ D₀)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) {f : ℤ → ℝ}
    (hf : ∀ m : ℤ, 0 ≤ f m ∧ f m ≤ 1)
    (hres : ∀ r₀ ∈ Finset.range D₀,
      Tendsto (fun r ↦ symAvg (K r) (fun u ↦ f ((r₀ : ℤ) + u * (D₀ : ℤ)))) atTop (nhds 0)) :
    Tendsto (fun r ↦ symAvg (D₀ * K r) f) atTop (nhds 0) := by
  have hsum_lim : Tendsto (fun r ↦ 2 * ∑ r₀ ∈ Finset.range D₀,
      symAvg (K r) (fun u ↦ f ((r₀ : ℤ) + u * (D₀ : ℤ)))) atTop (nhds 0) := by
    have h0 := tendsto_finsetSum (Finset.range D₀) hres
    simp only [Finset.sum_const_zero] at h0
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul h0
  have hbd_lim : Tendsto (fun r ↦ ((2 * (D₀ * K r) + 1 : ℕ) : ℝ)⁻¹ * (D₀ : ℝ))
      atTop (nhds 0) := by
    have hden : Tendsto (fun r ↦ ((2 * (D₀ * K r) + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp <| (tendsto_add_atTop_nat 1).comp <|
        (tendsto_atTop_mono (fun n ↦ by nlinarith : ∀ n, n ≤ 2 * (D₀ * n)) tendsto_id).comp hK
    simpa using (tendsto_inv_atTop_zero.comp hden).mul_const (D₀ : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun r ↦ symAvg_nonneg fun m ↦ (hf m).1) ?_
    (by simpa only [add_zero] using hsum_lim.add hbd_lim)
  filter_upwards [hK.eventually_ge_atTop 1] with r hKr1
  have hMk_pos : (0 : ℝ) < ((2 * (D₀ * K r) + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < ((2 * K r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let I : Finset ℤ := Finset.Icc (-(D₀ * K r : ℕ) : ℤ) ((D₀ * K r : ℕ) : ℤ)
  let T : Finset ℤ := (Finset.range D₀ ×ˢ Finset.Icc (-(K r : ℤ)) (K r : ℤ)).image
    fun p ↦ (p.1 : ℤ) + p.2 * (D₀ : ℤ)
  have hsumT_le : ∑ m ∈ T, f m ≤ ∑ r₀ ∈ Finset.range D₀,
      ∑ u ∈ Finset.Icc (-(K r : ℤ)) (K r : ℤ), f ((r₀ : ℤ) + u * (D₀ : ℤ)) :=
    (Finset.sum_image_le_of_nonneg fun _ _ ↦ (hf _).1).trans_eq (Finset.sum_product ..)
  have hcover : I ⊆ insert ((D₀ * K r : ℕ) : ℤ) T := fun m hm ↦ by
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
    by_cases htop : m = ((D₀ * K r : ℕ) : ℤ)
    · exact htop ▸ Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
      let u : ℤ := m / (D₀ : ℤ); let r₀ : ℕ := (m % (D₀ : ℤ)).toNat
      have hD₀Z : (0 : ℤ) < (D₀ : ℤ) := by omega
      have hmod_nn : 0 ≤ m % (D₀ : ℤ) := Int.emod_nonneg m hD₀Z.ne'
      have hr0_lt : (r₀ : ℤ) < (D₀ : ℤ) := by
        dsimp only [r₀]; rw [Int.toNat_of_nonneg hmod_nn]; exact Int.emod_lt_of_pos m hD₀Z
      have hr0_nn : (0 : ℤ) ≤ (r₀ : ℤ) := Int.natCast_nonneg r₀
      have hdiv : (r₀ : ℤ) + u * (D₀ : ℤ) = m := by
        rw [Int.toNat_of_nonneg hmod_nn, mul_comm]; exact Int.emod_add_mul_ediv m (D₀ : ℤ)
      have hm1' : -(K r : ℤ) * (D₀ : ℤ) ≤ (r₀ : ℤ) + u * (D₀ : ℤ) := by
        rw [hdiv]; push_cast at hm1; linarith
      have hm2' : (r₀ : ℤ) + u * (D₀ : ℤ) ≤ (K r : ℤ) * (D₀ : ℤ) := by
        rw [hdiv]; push_cast at hm2; linarith
      have hlo_lt : -(K r : ℤ) - 1 < u := by nlinarith
      exact ⟨(r₀, u), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩⟩, hdiv⟩
  have hsumI_le : ∑ m ∈ I, f m ≤ (∑ m ∈ T, f m) + (D₀ : ℝ) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcover (fun m _ _ ↦ (hf m).1)
    have h2 : ∑ m ∈ insert ((D₀ * K r : ℕ) : ℤ) T, f m ≤ (∑ m ∈ T, f m) + 1 := by
      by_cases hmem : ((D₀ * K r : ℕ) : ℤ) ∈ T
      · rw [Finset.insert_eq_of_mem hmem]; linarith
      · rw [Finset.sum_insert hmem]; linarith [(hf ((D₀ * K r : ℕ) : ℤ)).2]
    linarith [(by exact_mod_cast hD₀ : (1 : ℝ) ≤ (D₀ : ℝ))]
  have hinv_le : ((2 * (D₀ * K r) + 1 : ℕ) : ℝ)⁻¹ ≤ 2 * ((2 * K r + 1 : ℕ) : ℝ)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀' hMk_pos]
    have hreal : ((2 * K r + 1 : ℕ) : ℝ) ≤ 2 * ((2 * (D₀ * K r) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * K r + 1 ≤ 2 * (2 * (D₀ * K r) + 1) by nlinarith)
    have hmul := mul_le_mul_of_nonneg_right hreal (inv_nonneg.mpr hK_pos.le)
    rw [mul_inv_cancel₀ hK_pos.ne'] at hmul; linarith
  have hT_nn : 0 ≤ ∑ m ∈ T, f m := Finset.sum_nonneg fun m _ ↦ (hf m).1
  rw [symAvg]
  calc ((2 * (D₀ * K r) + 1 : ℕ) : ℝ)⁻¹ * ∑ m ∈ I, f m
      ≤ ((2 * (D₀ * K r) + 1 : ℕ) : ℝ)⁻¹ * ((∑ m ∈ T, f m) + (D₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left hsumI_le (by positivity)
    _ ≤ (2 * ((2 * K r + 1 : ℕ) : ℝ)⁻¹) * (∑ m ∈ T, f m) +
        ((2 * (D₀ * K r) + 1 : ℕ) : ℝ)⁻¹ * (D₀ : ℝ) := by
        rw [mul_add]; linarith [mul_le_mul_of_nonneg_right hinv_le hT_nn]
    _ ≤ (2 * ∑ r₀ ∈ Finset.range D₀,
          symAvg (K r) (fun u ↦ f ((r₀ : ℤ) + u * (D₀ : ℤ)))) +
        ((2 * (D₀ * K r) + 1 : ℕ) : ℝ)⁻¹ * (D₀ : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hsumT_le (by positivity : (0 : ℝ) ≤
          2 * ((2 * K r + 1 : ℕ) : ℝ)⁻¹)
        simp only [symAvg, ← Finset.mul_sum]; linarith

/-- Extracts a cyclic generator `q ∈ Γ₃` and quotient coordinate `coord : Γ₃ →+ ℤ` modulo `L'`
when `Γ₃ ≤ L' ⊔ ℤv` has finite index and `v ∉ realSpan L'`. -/
theorem exists_cyclic_quotient_coord {L' Γ₃ : AddSubgroup (Fin 2 → ℤ)}
    (hΓ₃ : Γ₃.FiniteIndex) {v : Fin 2 → ℤ}
    (hv_not : intToRealVec v ∉ realSpan L') (hle : Γ₃ ≤ L' ⊔ AddSubgroup.zmultiples v) :
    ∃ (q : Fin 2 → ℤ) (hq : q ∈ Γ₃) (coord : Γ₃ →+ ℤ),
      coord ⟨q, hq⟩ = 1 ∧ (∀ γ : Γ₃, γ.1 - coord γ • q ∈ L' ⊓ Γ₃) ∧
      (∀ γ : Γ₃, coord γ = 0 ↔ γ.1 ∈ L') := by
  classical
  have hv_scale_not : ∀ d : ℤ, d ≠ 0 → d • v ∉ L' := fun d hd hmem ↦ by
    have hs : intToRealVec (d • v) ∈ realSpan L' := Submodule.subset_span ⟨_, hmem, rfl⟩
    rw [intToRealVec_zsmul] at hs
    have hsm := Submodule.smul_mem _ ((d : ℝ)⁻¹) hs
    rw [smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hd), one_smul] at hsm; exact hv_not hsm
  have huniq : ∀ x : Fin 2 → ℤ, x ∈ L' ⊔ AddSubgroup.zmultiples v →
      ∃! d : ℤ, x - d • v ∈ L' := fun x hx ↦ by
    obtain ⟨ℓ, hℓ, _, ⟨d, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.mp hx
    refine ⟨d, by simpa using hℓ, fun d' hd' ↦ by_contra fun hne ↦
      hv_scale_not (d - d') (sub_ne_zero.mpr (Ne.symm hne)) <| by
        rw [show (d - d') • v = (ℓ + d • v - d' • v) - ℓ by rw [sub_smul]; abel]
        exact L'.sub_mem hd' hℓ⟩
  let fψ : Γ₃ → ℤ := fun γ ↦ (huniq γ.1 (hle γ.2)).exists.choose
  have hfψ_mem : ∀ γ : Γ₃, γ.1 - fψ γ • v ∈ L' := fun γ ↦ (huniq γ.1 (hle γ.2)).exists.choose_spec
  have hfψ_uniq : ∀ (γ : Γ₃) (d : ℤ), γ.1 - d • v ∈ L' → fψ γ = d := fun γ d hd ↦
    (huniq γ.1 (hle γ.2)).unique (hfψ_mem γ) hd
  let ψ : Γ₃ →+ ℤ :=
    { toFun := fψ, map_zero' := hfψ_uniq 0 0 (by simp)
      map_add' := fun a b ↦ hfψ_uniq (a + b) (fψ a + fψ b) <| by
        change (a.1 + b.1) - (fψ a + fψ b) • v ∈ L'
        rw [show (a.1 + b.1) - (fψ a + fψ b) • v =
            (a.1 - fψ a • v) + (b.1 - fψ b • v) by rw [add_smul]; abel]
        exact L'.add_mem (hfψ_mem a) (hfψ_mem b) }
  have hψ_ker : ∀ γ : Γ₃, ψ γ = 0 ↔ γ.1 ∈ L' := fun γ ↦
    ⟨fun h0 ↦ by
        have h := hfψ_mem γ; change γ.1 - ψ γ • v ∈ L' at h; rwa [h0, zero_smul, sub_zero] at h,
     fun hγL ↦ hfψ_uniq γ 0 (by simpa using hγL)⟩
  have hpos_ex : ∃ n : ℕ, 0 < n ∧ ∃ γ : Γ₃, ψ γ = (n : ℤ) := by
    have _ : Γ₃.FiniteIndex := hΓ₃
    let γ₀ : Γ₃ := ⟨(Γ₃.index : ℤ) • v, by
      rw [natCast_zsmul]; exact AddSubgroup.nsmul_index_mem _ _⟩
    have hne : ψ γ₀ ≠ 0 := fun h0 ↦
      hv_scale_not (Γ₃.index : ℤ) (Int.natCast_ne_zero.mpr Γ₃.index_ne_zero) ((hψ_ker γ₀).mp h0)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(-ψ γ₀).toNat, by omega, -γ₀, by rw [map_neg, Int.toNat_of_nonneg (by omega)]⟩
    · exact ⟨(ψ γ₀).toNat, by omega, γ₀, (Int.toNat_of_nonneg (by omega)).symm⟩
  let g : ℕ := Nat.find hpos_ex
  have hg_spec := Nat.find_spec hpos_ex
  obtain ⟨q_sub, hq_ψ⟩ := hg_spec.2
  have hg_dvd : ∀ γ : Γ₃, (g : ℤ) ∣ ψ γ := fun γ ↦ by
    let r : ℤ := ψ γ % (g : ℤ); let k : ℤ := ψ γ / (g : ℤ)
    have hgZ : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg_spec.1
    have hr_nn : 0 ≤ r := Int.emod_nonneg _ hgZ.ne'
    have hr_lt : r < (g : ℤ) := Int.emod_lt_of_pos _ hgZ
    have hψ_rem : ψ (γ - k • q_sub) = r := by
      rw [map_sub, map_zsmul, hq_ψ, smul_eq_mul, mul_comm]
      have hdiv := Int.emod_add_mul_ediv (ψ γ) (g : ℤ); dsimp only [r, k]; linarith
    by_contra hndvd
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nn fun h0 ↦ hndvd (Int.dvd_of_emod_eq_zero h0.symm)
    have := Nat.find_min' hpos_ex ⟨(by omega : 0 < r.toNat),
      ⟨γ - k • q_sub, by rw [hψ_rem, Int.toNat_of_nonneg hr_nn]⟩⟩
    omega
  let coord : Γ₃ →+ ℤ :=
    { toFun := fun γ ↦ ψ γ / (g : ℤ), map_zero' := by simp
      map_add' := fun a b ↦ by rw [map_add, Int.add_ediv_of_dvd_left (hg_dvd a)] }
  have hcmul : ∀ γ : Γ₃, coord γ * (g : ℤ) = ψ γ := fun γ ↦ by
    change (ψ γ / (g : ℤ)) * (g : ℤ) = ψ γ; rw [mul_comm]; exact Int.mul_ediv_cancel' (hg_dvd γ)
  refine ⟨q_sub.1, q_sub.2, coord, by
      change ψ q_sub / (g : ℤ) = 1; rw [hq_ψ, Int.ediv_self (by omega)],
    fun γ ↦ ⟨(hψ_ker (γ - coord γ • q_sub)).mp (by
      rw [map_sub, map_zsmul, hq_ψ, smul_eq_mul, hcmul, sub_self]),
      Γ₃.sub_mem γ.2 (Γ₃.zsmul_mem q_sub.2 _)⟩,
    fun γ ↦ ⟨fun h0 ↦ (hψ_ker γ).mp (by rw [← hcmul γ, h0, zero_mul]),
      fun hL ↦ by change ψ γ / (g : ℤ) = 0; rw [(hψ_ker γ).mpr hL, Int.zero_ediv]⟩⟩

/-- If `C + b x ∈ [0, 1]` on a coset `z + Γ₃` and the integer-valued function `b` is not constant
there, then `C + b x` takes only the values `0` and `1` and attains both on `z + Γ₃`. -/
theorem two_values_force_zero_one {Γ₃ : AddSubgroup (Fin 2 → ℤ)} {z : Fin 2 → ℤ}
    {b : (Fin 2 → ℤ) → ℤ} {C : ℝ}
    (h01 : ∀ x, x - z ∈ Γ₃ → 0 ≤ C + (b x : ℝ) ∧ C + (b x : ℝ) ≤ 1)
    (hnc : ¬ ∀ x y, x - z ∈ Γ₃ → y - z ∈ Γ₃ → b x = b y) :
    (∀ x, x - z ∈ Γ₃ → C + (b x : ℝ) = 0 ∨ C + (b x : ℝ) = 1) ∧
    (∃ x₀, x₀ - z ∈ Γ₃ ∧ C + (b x₀ : ℝ) = 0) ∧
    (∃ x₁, x₁ - z ∈ Γ₃ ∧ C + (b x₁ : ℝ) = 1) := by
  push Not at hnc; obtain ⟨x₁, x₂, hx₁, hx₂, hne⟩ := hnc
  have h1 := h01 x₁ hx₁; have h2 := h01 x₂ hx₂
  have hdiff_le : |b x₁ - b x₂| ≤ 1 := by
    exact_mod_cast (abs_le.mpr ⟨by linarith, by linarith⟩ : |(b x₁ : ℝ) - (b x₂ : ℝ)| ≤ 1)
  have hdiff_int : |b x₁ - b x₂| = 1 := by
    rcases abs_cases (b x₁ - b x₂) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  obtain ⟨y₀, hy₀, y₁, hy₁, hstep⟩ : ∃ y₀, y₀ - z ∈ Γ₃ ∧ ∃ y₁, y₁ - z ∈ Γ₃ ∧ b y₁ = b y₀ + 1 := by
    rcases eq_or_eq_neg_of_abs_eq hdiff_int with h | h
    · exact ⟨x₂, hx₂, x₁, hx₁, by omega⟩
    · exact ⟨x₁, hx₁, x₂, hx₂, by omega⟩
  have hy0_bd := h01 y₀ hy₀; have hy1_bd := h01 y₁ hy₁
  have hby1 : (b y₁ : ℝ) = (b y₀ : ℝ) + 1 := by exact_mod_cast hstep
  have hC_eq : C = -(b y₀ : ℝ) := by linarith
  refine ⟨fun x hx ↦ ?_, ⟨y₀, hy₀, by linarith⟩, ⟨y₁, hy₁, by linarith⟩⟩
  have hx_bd := h01 x hx; rw [hC_eq] at hx_bd ⊢
  have h0 : (0 : ℤ) ≤ b x - b y₀ := by
    exact_mod_cast (by linarith : (0 : ℝ) ≤ (b x : ℝ) - (b y₀ : ℝ))
  have h1' : b x - b y₀ ≤ 1 := by exact_mod_cast (by linarith : (b x : ℝ) - (b y₀ : ℝ) ≤ 1)
  rcases (by omega : b x = b y₀ ∨ b x = b y₀ + 1) with h | h
  · left; linarith [(by exact_mod_cast h : (b x : ℝ) = (b y₀ : ℝ))]
  · right; linarith [(by exact_mod_cast h : (b x : ℝ) = (b y₀ : ℝ) + 1)]

end SymAvg

end Papers.arxiv_2301_11255
