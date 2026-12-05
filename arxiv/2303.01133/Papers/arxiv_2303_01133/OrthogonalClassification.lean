module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Panja, "Acceptability of classical
   groups in non-zero characteristic", arXiv:2303.01133, https://arxiv.org/abs/2303.01133, DOI:
   https://doi.org/10.1016/j.laa.2023.03.025. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01133.OrthogonalGroups
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
import PaperLib.LinearAlgebra.QuadraticForm.CharTwoClassification
import Mathlib.Algebra.CharP.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv

/-!
# Non-Degenerate Quadratic Forms and Orthogonal Group Unacceptability

This module proves that the standard quadratic forms `stdEvenQuadraticForm` and
`stdOddQuadraticForm` are non-degenerate in every characteristic, classifies all non-degenerate
quadratic forms on finite-dimensional vector spaces over an algebraically closed field (in both
characteristic `2` and characteristic `≠ 2`), and deduces that the orthogonal group
`TauCeti.QuadraticMap.orthogonalGroup Q` of any non-degenerate quadratic form `Q` in dimension
at least `4` over an algebraically closed field of prime characteristic is not acceptable
(`conju.tex:33-34` and Section 6 of `arXiv:2303.01133`).

All results are proved under standard Lean axioms.

## Main declarations

- `nondegenerate_stdEvenQuadraticForm`: `stdEvenQuadraticForm K m` is non-degenerate over any
  field `K`.
- `nondegenerate_stdOddQuadraticForm`: `stdOddQuadraticForm K m α` is non-degenerate over any
  field `K` whenever `α ≠ 0`.
- `equivalent_stdEvenQuadraticForm_of_even_finrank`: every non-degenerate quadratic form on a
  `2m`-dimensional space over an algebraically closed field is equivalent to
  `stdEvenQuadraticForm K m`.
- `equivalent_stdOddQuadraticForm_of_odd_finrank`: every non-degenerate quadratic form on a
  `(2m + 1)`-dimensional space over an algebraically closed field is equivalent to
  `stdOddQuadraticForm K m 1`.
- `not_isAcceptable_orthogonalGroup_of_nondegenerate`: for every non-degenerate quadratic form
  `Q` in dimension `≥ 4` over an algebraically closed field of prime characteristic,
  `TauCeti.QuadraticMap.orthogonalGroup Q` is not acceptable.
-/

public section

namespace Papers.arxiv_2303_01133

universe u v

section StandardFormsNondegenerate

private theorem polar_stdEven_eq {K : Type u} [Field K] (m : ℕ)
    (u v : Fin (2 * m) → K) :
    QuadraticMap.polar (stdEvenQuadraticForm K m) u v =
      ∑ i : Fin m, (u ⟨i.1, by omega⟩ * v ⟨2 * m - 1 - i.1, by omega⟩ +
        u ⟨2 * m - 1 - i.1, by omega⟩ * v ⟨i.1, by omega⟩) := by
  change stdEvenQuadraticForm K m (u + v) - stdEvenQuadraticForm K m u -
      stdEvenQuadraticForm K m v = _
  rw [stdEvenQuadraticForm_apply, stdEvenQuadraticForm_apply, stdEvenQuadraticForm_apply,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply]
  ring

private theorem ker_polarBilin_stdEvenQuadraticForm {K : Type u} [Field K] (m : ℕ) :
    (stdEvenQuadraticForm K m).polarBilin.ker = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]
  intro u hu
  have hpol : ∀ v : Fin (2 * m) → K, QuadraticMap.polar (stdEvenQuadraticForm K m) u v = 0 := by
    intro v
    have hv := LinearMap.congr_fun (LinearMap.mem_ker.mp hu) v
    simpa only [QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply] using hv
  ext j
  simp only [Pi.zero_apply]
  by_cases hj : j.1 < m
  · let t : Fin (2 * m) := ⟨2 * m - 1 - j.1, by omega⟩
    have h0 := hpol (Pi.single t 1)
    rw [polar_stdEven_eq] at h0
    have hsum :
        (∑ i : Fin m,
          (u ⟨i.1, by omega⟩ * Pi.single (M := fun _ ↦ K) t 1 ⟨2 * m - 1 - i.1, by omega⟩ +
          u ⟨2 * m - 1 - i.1, by omega⟩ * Pi.single (M := fun _ ↦ K) t 1 ⟨i.1, by omega⟩)) =
          u j := by
      rw [Finset.sum_eq_single (⟨j.1, hj⟩ : Fin m)]
      · have hne : (⟨j.1, by omega⟩ : Fin (2 * m)) ≠ t := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [t] at hv
          omega
        have heq : (⟨2 * m - 1 - j.1, by omega⟩ : Fin (2 * m)) = t := rfl
        have hj' : (⟨j.1, by omega⟩ : Fin (2 * m)) = j := Fin.ext rfl
        simp [heq, hne, hj']
      · intro i _ hi
        have hne1 : (⟨2 * m - 1 - i.1, by omega⟩ : Fin (2 * m)) ≠ t := by
          intro h
          apply hi
          rw [Fin.ext_iff] at h
          dsimp [t] at h
          exact Fin.ext (by dsimp; omega)
        have hne2 : (⟨i.1, by omega⟩ : Fin (2 * m)) ≠ t := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [t] at hv
          omega
        simp [hne1, hne2]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rwa [hsum] at h0
  · let k : Fin m := ⟨2 * m - 1 - j.1, by omega⟩
    let t : Fin (2 * m) := ⟨k.1, by omega⟩
    have h0 := hpol (Pi.single t 1)
    rw [polar_stdEven_eq] at h0
    have hsum :
        (∑ i : Fin m,
          (u ⟨i.1, by omega⟩ * Pi.single (M := fun _ ↦ K) t 1 ⟨2 * m - 1 - i.1, by omega⟩ +
          u ⟨2 * m - 1 - i.1, by omega⟩ * Pi.single (M := fun _ ↦ K) t 1 ⟨i.1, by omega⟩)) =
          u j := by
      rw [Finset.sum_eq_single k]
      · have hne : j ≠ t := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [t, k] at hv
          omega
        have heq : (⟨k.1, by omega⟩ : Fin (2 * m)) = t := rfl
        have hj' : (⟨2 * m - 1 - k.1, by omega⟩ : Fin (2 * m)) = j := by
          apply Fin.ext
          dsimp [k]
          omega
        simp [heq, hne, hj']
      · intro i _ hi
        have hne1 : (⟨2 * m - 1 - i.1, by omega⟩ : Fin (2 * m)) ≠ t := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [t, k] at hv
          omega
        have hne2 : (⟨i.1, by omega⟩ : Fin (2 * m)) ≠ t := by
          intro h
          apply hi
          have hv := congrArg Fin.val h
          dsimp [t] at hv
          exact Fin.ext hv
        simp [hne1, hne2]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rwa [hsum] at h0

/-- The standard even-dimensional hyperbolic quadratic form `stdEvenQuadraticForm K m` is
non-degenerate over any field `K` (in every characteristic). -/
theorem nondegenerate_stdEvenQuadraticForm {K : Type u} [Field K] (m : ℕ) :
    (stdEvenQuadraticForm K m).Nondegenerate := by
  have hker := ker_polarBilin_stdEvenQuadraticForm (K := K) m
  refine ⟨?_, ?_⟩
  · exact le_antisymm ((stdEvenQuadraticForm K m).radical_le_ker_polarBilin.trans hker.le) bot_le
  · rw [hker]
    simp

private theorem polar_stdOdd_eq {K : Type u} [Field K] (m : ℕ) (α : K)
    (u v : Fin (2 * m + 1) → K) :
    QuadraticMap.polar (stdOddQuadraticForm K m α) u v =
      (∑ i : Fin m, (u ⟨i.1, by omega⟩ * v ⟨2 * m - i.1, by omega⟩ +
        u ⟨2 * m - i.1, by omega⟩ * v ⟨i.1, by omega⟩)) +
        2 * α * u ⟨m, by omega⟩ * v ⟨m, by omega⟩ := by
  change stdOddQuadraticForm K m α (u + v) - stdOddQuadraticForm K m α u -
      stdOddQuadraticForm K m α v = _
  rw [stdOddQuadraticForm_apply, stdOddQuadraticForm_apply, stdOddQuadraticForm_apply]
  have hsum :
      (∑ i : Fin m, (u + v) ⟨i.1, by omega⟩ * (u + v) ⟨2 * m - i.1, by omega⟩) -
        (∑ i : Fin m, u ⟨i.1, by omega⟩ * u ⟨2 * m - i.1, by omega⟩) -
        (∑ i : Fin m, v ⟨i.1, by omega⟩ * v ⟨2 * m - i.1, by omega⟩) =
      ∑ i : Fin m, (u ⟨i.1, by omega⟩ * v ⟨2 * m - i.1, by omega⟩ +
        u ⟨2 * m - i.1, by omega⟩ * v ⟨i.1, by omega⟩) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply]
    ring
  have hmid :
      α * (u + v) ⟨m, by omega⟩ * (u + v) ⟨m, by omega⟩ -
        α * u ⟨m, by omega⟩ * u ⟨m, by omega⟩ -
        α * v ⟨m, by omega⟩ * v ⟨m, by omega⟩ =
      2 * α * u ⟨m, by omega⟩ * v ⟨m, by omega⟩ := by
    simp only [Pi.add_apply]
    ring
  linear_combination hsum + hmid

private theorem ker_polarBilin_stdOdd_apply_eq_zero {K : Type u} [Field K] (m : ℕ) (α : K)
    {u : Fin (2 * m + 1) → K} (hu : u ∈ (stdOddQuadraticForm K m α).polarBilin.ker)
    {j : Fin (2 * m + 1)} (hj : j.1 ≠ m) : u j = 0 := by
  classical
  have hpol : ∀ v : Fin (2 * m + 1) → K,
      QuadraticMap.polar (stdOddQuadraticForm K m α) u v = 0 := by
    intro v
    have hv := LinearMap.congr_fun (LinearMap.mem_ker.mp hu) v
    simpa only [QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply] using hv
  by_cases hlt : j.1 < m
  · let t : Fin (2 * m + 1) := ⟨2 * m - j.1, by omega⟩
    have h0 := hpol (Pi.single t 1)
    rw [polar_stdOdd_eq] at h0
    have hmid : (⟨m, by omega⟩ : Fin (2 * m + 1)) ≠ t := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [t] at hv
      omega
    have hsum :
        (∑ i : Fin m,
          (u ⟨i.1, by omega⟩ * Pi.single (M := fun _ ↦ K) t 1 ⟨2 * m - i.1, by omega⟩ +
          u ⟨2 * m - i.1, by omega⟩ * Pi.single (M := fun _ ↦ K) t 1 ⟨i.1, by omega⟩)) =
          u j := by
      rw [Finset.sum_eq_single (⟨j.1, hlt⟩ : Fin m)]
      · have hne : (⟨j.1, by omega⟩ : Fin (2 * m + 1)) ≠ t := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [t] at hv
          omega
        have heq : (⟨2 * m - j.1, by omega⟩ : Fin (2 * m + 1)) = t := rfl
        have hj' : (⟨j.1, by omega⟩ : Fin (2 * m + 1)) = j := Fin.ext rfl
        simp [heq, hne, hj']
      · intro i _ hi
        have hne1 : (⟨2 * m - i.1, by omega⟩ : Fin (2 * m + 1)) ≠ t := by
          intro h
          apply hi
          rw [Fin.ext_iff] at h
          dsimp [t] at h
          exact Fin.ext (by dsimp; omega)
        have hne2 : (⟨i.1, by omega⟩ : Fin (2 * m + 1)) ≠ t := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [t] at hv
          omega
        simp [hne1, hne2]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsum] at h0
    simpa [hmid] using h0
  · let k : Fin m := ⟨2 * m - j.1, by omega⟩
    let t : Fin (2 * m + 1) := ⟨k.1, by omega⟩
    have h0 := hpol (Pi.single t 1)
    rw [polar_stdOdd_eq] at h0
    have hmid : (⟨m, by omega⟩ : Fin (2 * m + 1)) ≠ t := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [t, k] at hv
      omega
    have hsum :
        (∑ i : Fin m,
          (u ⟨i.1, by omega⟩ * Pi.single (M := fun _ ↦ K) t 1 ⟨2 * m - i.1, by omega⟩ +
          u ⟨2 * m - i.1, by omega⟩ * Pi.single (M := fun _ ↦ K) t 1 ⟨i.1, by omega⟩)) =
          u j := by
      rw [Finset.sum_eq_single k]
      · have hne : j ≠ t := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [t, k] at hv
          omega
        have heq : (⟨k.1, by omega⟩ : Fin (2 * m + 1)) = t := rfl
        have hj' : (⟨2 * m - k.1, by omega⟩ : Fin (2 * m + 1)) = j := by
          apply Fin.ext
          dsimp [k]
          omega
        simp [heq, hne, hj']
      · intro i _ hi
        have hne1 : (⟨2 * m - i.1, by omega⟩ : Fin (2 * m + 1)) ≠ t := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [t, k] at hv
          omega
        have hne2 : (⟨i.1, by omega⟩ : Fin (2 * m + 1)) ≠ t := by
          intro h
          apply hi
          have hv := congrArg Fin.val h
          dsimp [t] at hv
          exact Fin.ext hv
        simp [hne1, hne2]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsum] at h0
    simpa [hmid] using h0

/-- The standard odd-dimensional quadratic form `stdOddQuadraticForm K m α` is non-degenerate
over any field `K` (in every characteristic) whenever `α ≠ 0`. -/
theorem nondegenerate_stdOddQuadraticForm {K : Type u} [Field K] (m : ℕ) {α : K}
    (hα : α ≠ 0) : (stdOddQuadraticForm K m α).Nondegenerate := by
  classical
  refine ⟨?_, ?_⟩
  · rw [Submodule.eq_bot_iff]
    intro u hu
    have hker : u ∈ (stdOddQuadraticForm K m α).polarBilin.ker :=
      (stdOddQuadraticForm K m α).radical_le_ker_polarBilin hu
    have hne : ∀ j : Fin (2 * m + 1), j.1 ≠ m → u j = 0 :=
      fun j hj ↦ ker_polarBilin_stdOdd_apply_eq_zero m α hker hj
    have hQu : stdOddQuadraticForm K m α u = 0 := (QuadraticMap.mem_radical_iff'.mp hu).1
    rw [stdOddQuadraticForm_apply] at hQu
    have hsum0 : (∑ i : Fin m, u ⟨i.1, by omega⟩ * u ⟨2 * m - i.1, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hne ⟨i.1, by omega⟩ (by dsimp; omega), zero_mul]
    rw [hsum0, zero_add] at hQu
    have hum : u ⟨m, by omega⟩ = 0 := by
      rcases mul_eq_zero.mp hQu with h1 | h2
      · exact (mul_eq_zero.mp h1).resolve_left hα
      · exact h2
    ext j
    simp only [Pi.zero_apply]
    by_cases hj : j.1 = m
    · exact (congrArg u (Fin.ext hj)).trans hum
    · exact hne j hj
  · let e : Fin (2 * m + 1) → K := Pi.single (⟨m, by omega⟩ : Fin (2 * m + 1)) 1
    have hle : (stdOddQuadraticForm K m α).polarBilin.ker ≤ Submodule.span K {e} := by
      intro u hu
      have hu_eq : u = u ⟨m, by omega⟩ • e := by
        ext j
        by_cases hj : j.1 = m
        · have hj' : j = ⟨m, by omega⟩ := Fin.ext hj
          rw [hj']
          simp [e]
        · have hne : j ≠ (⟨m, by omega⟩ : Fin (2 * m + 1)) := fun h ↦ hj (congrArg Fin.val h)
          simp [e, hne, ker_polarBilin_stdOdd_apply_eq_zero m α hu hj]
      rw [hu_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e))
    exact (Submodule.rank_mono hle).trans ((rank_span_le ({e} : Set _)).trans (by simp))

end StandardFormsNondegenerate

section CharNotTwoClassification

private theorem equivalent_sumSquares_of_nondegenerate_of_two_ne_zero
    {K : Type u} [Field K] [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) {n : ℕ} (hdim : Module.finrank K V = n) :
    Q.Equivalent (QuadraticMap.weightedSumSquares K (fun _ : Fin n ↦ (1 : K))) := by
  subst hdim
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  have hassoc_nd : (QuadraticMap.associated (R := K) Q).Nondegenerate :=
    QuadraticMap.nondegenerate_associated_iff.mpr hQ
  have hrefl : (QuadraticMap.associated (R := K) Q).IsRefl := by
    intro x y hxy
    have hflip := LinearMap.congr_fun (LinearMap.congr_fun (QuadraticMap.associated_flip K Q) y) x
    have hsym : QuadraticMap.associated (R := K) Q y x =
        QuadraticMap.associated (R := K) Q x y := by
      simpa using hflip.symm
    rw [hsym, hxy]
  have hassoc_sep : (QuadraticMap.associated (R := K) Q).SeparatingLeft :=
    (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hrefl).mp hassoc_nd
  obtain ⟨w, hw⟩ := QuadraticForm.equivalent_weightedSumSquares_units_of_nondegenerate' Q hassoc_sep
  have hsq : ∀ i : Fin (Module.finrank K V), ∃ u : Kˣ, (1 : K) * (u : K) ^ 2 = (w i : K) := by
    intro i
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (w i : K) (by decide : 0 < 2)
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide : 2 ≠ 0)] at hz
      exact (w i).ne_zero hz.symm
    refine ⟨Units.mk0 z hz0, ?_⟩
    simp [hz]
  choose u hu using hsq
  exact hw.trans ⟨QuadraticForm.isometryEquivWeightedSumSquaresWeightedSumSquares u hu⟩

end CharNotTwoClassification

section CharTwoClassification

private def hyperbolicSpaceEquivStdEven (K : Type u) [CommRing K] (m : ℕ) :
    (QuadraticForm.hyperbolicSpace K m).IsometryEquiv (stdEvenQuadraticForm K m) where
  toFun p j :=
    if hj : j.1 < m then p.1 ⟨j.1, hj⟩ else p.2 ⟨2 * m - 1 - j.1, by omega⟩
  invFun v :=
    (fun i ↦ v ⟨i.1, by omega⟩, fun i ↦ v ⟨2 * m - 1 - i.1, by omega⟩)
  map_add' p q := by
    ext j
    by_cases hj : j.1 < m <;> simp [hj]
  map_smul' c p := by
    ext j
    by_cases hj : j.1 < m <;> simp [hj]
  left_inv p := by
    rcases p with ⟨x, y⟩
    refine Prod.ext ?_ ?_
    · funext i
      simp [i.2]
    · funext i
      have hnot : ¬ (2 * m - 1 - i.1) < m := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg y (Fin.ext (by dsimp; omega))
  right_inv v := by
    ext j
    by_cases hj : j.1 < m
    · simp only [hj, ↓reduceDIte]
    · simp only [hj, ↓reduceDIte]
      exact congrArg v (Fin.ext (by dsimp; omega))
  map_app' p := by
    rw [stdEvenQuadraticForm_apply, QuadraticForm.hyperbolicSpace_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : i.1 < m := i.2
    have h2 : ¬ (2 * m - 1 - i.1) < m := by omega
    simp only [h1, h2, ↓reduceDIte]
    have h3 : (⟨2 * m - 1 - (2 * m - 1 - i.1), by omega⟩ : Fin m) = i :=
      Fin.ext (by dsimp; omega)
    rw [h3]

private def oddCoordEquiv (K : Type u) [CommRing K] (m : ℕ) :
    (Fin (2 * m + 1) → K) ≃ₗ[K] K × ((Fin m → K) × (Fin m → K)) where
  toFun v :=
    (v ⟨m, by omega⟩, (fun i ↦ v ⟨i.1, by omega⟩, fun i ↦ v ⟨2 * m - i.1, by omega⟩))
  invFun t j :=
    if hj : j.1 = m then t.1
    else if hj' : j.1 < m then t.2.1 ⟨j.1, hj'⟩
    else t.2.2 ⟨2 * m - j.1, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    ext j
    dsimp only
    by_cases hm : j.1 = m
    · simp only [hm, ↓reduceDIte]
      exact congrArg v (Fin.ext hm.symm)
    · by_cases hlt : j.1 < m
      · simp only [hm, hlt, ↓reduceDIte]
      · simp only [hm, hlt, ↓reduceDIte]
        exact congrArg v (Fin.ext (by dsimp; omega))
  right_inv t := by
    rcases t with ⟨a, x, y⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · funext i
      have hne : i.1 ≠ m := by omega
      simp only [hne, i.2, ↓reduceDIte]
    · funext i
      have hne : 2 * m - i.1 ≠ m := by omega
      have hnot : ¬ (2 * m - i.1) < m := by omega
      simp only [hne, hnot, ↓reduceDIte]
      exact congrArg y (Fin.ext (by dsimp; omega))

private theorem nondegenerate_polarBilin_restrict_of_isCompl_ker
    {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) {W : Submodule K V} (hRW : IsCompl Q.polarBilin.ker W) :
    (Q.restrict W).polarBilin.Nondegenerate := by
  have hsep : (Q.restrict W).polarBilin.SeparatingLeft := by
    intro w hw
    have hwR : w.1 ∈ Q.polarBilin.ker := by
      rw [LinearMap.mem_ker]
      ext v
      simp only [QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply]
      let pair := (Submodule.prodEquivOfIsCompl Q.polarBilin.ker W hRW).symm v
      have hv : pair.1.1 + pair.2.1 = v := by
        have h := (Submodule.prodEquivOfIsCompl Q.polarBilin.ker W hRW).apply_symm_apply v
        simpa only [Submodule.coe_prodEquivOfIsCompl'] using h
      rw [← hv, ← QuadraticMap.polarBilin_apply_apply, map_add]
      have h1 : Q.polarBilin w.1 pair.1.1 = 0 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
        have hp := LinearMap.congr_fun (LinearMap.mem_ker.mp pair.1.2) w.1
        simpa only [QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply] using hp
      have h2 : Q.polarBilin w.1 pair.2.1 = 0 := by
        have hy := hw pair.2
        simpa only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
          QuadraticMap.restrict_apply, Submodule.coe_add] using hy
      rw [h1, h2, add_zero]
    have hw0 : w.1 = 0 := Submodule.disjoint_def.mp hRW.disjoint w.1 hwR w.2
    exact Subtype.ext hw0
  refine ⟨hsep, fun y hy ↦ hsep y fun x ↦ ?_⟩
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
  exact hy x

private theorem finrank_ker_polarBilin_le_one
    {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    Module.finrank K Q.polarBilin.ker ≤ 1 := by
  have hcard : (Module.finrank K Q.polarBilin.ker : Cardinal) ≤ (1 : ℕ) := by
    rw [Module.finrank_eq_rank, Nat.cast_one]
    exact hQ.rank_rad_polar_le
  exact Nat.cast_le.mp hcard

end CharTwoClassification

section MainClassification

/-- Over an algebraically closed field `K` (of any characteristic), every non-degenerate
quadratic form on a `2m`-dimensional vector space is equivalent to `stdEvenQuadraticForm K m`. -/
theorem equivalent_stdEvenQuadraticForm_of_even_finrank
    {K : Type u} [Field K] [IsAlgClosed K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) {m : ℕ} (hdim : Module.finrank K V = 2 * m) :
    Q.Equivalent (stdEvenQuadraticForm K m) := by
  by_cases h2 : (2 : K) = 0
  · have hchar2 : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h2)
    have hR_le : Module.finrank K Q.polarBilin.ker ≤ 1 := finrank_ker_polarBilin_le_one Q hQ
    obtain ⟨W, hRW⟩ := Submodule.exists_isCompl Q.polarBilin.ker
    have hW_nd : (Q.restrict W).polarBilin.Nondegenerate :=
      nondegenerate_polarBilin_restrict_of_isCompl_ker Q hRW
    have hW_even : Even (Module.finrank K W) :=
      (QuadraticForm.even_finrank_and_equivalent_hyperbolicSpace (Q.restrict W) hW_nd
        (fun c ↦ Field.exists_sq_add_self_eq_of_isSepClosed c)).1
    have hsum : Module.finrank K Q.polarBilin.ker + Module.finrank K W = Module.finrank K V :=
      Submodule.finrank_add_eq_of_isCompl hRW
    have hR0 : Module.finrank K Q.polarBilin.ker = 0 := by
      rcases hW_even with ⟨k, hk⟩
      omega
    have hker_bot : Q.polarBilin.ker = ⊥ := Submodule.finrank_eq_zero.mp hR0
    have hpol_sep : Q.polarBilin.SeparatingLeft := by
      intro x hx
      have hxker : x ∈ Q.polarBilin.ker := by
        rw [LinearMap.mem_ker]
        ext y
        exact hx y
      rw [hker_bot] at hxker
      exact hxker
    have hpol_nd : Q.polarBilin.Nondegenerate := by
      refine ⟨hpol_sep, fun y hy ↦ hpol_sep y fun x ↦ ?_⟩
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
      exact hy x
    have hhyp := QuadraticForm.equivalent_hyperbolicSpace_of_charTwo_of_isAlgClosed Q hpol_nd
    have hdiv : Module.finrank K V / 2 = m := by omega
    rw [hdiv] at hhyp
    exact hhyp.trans ⟨hyperbolicSpaceEquivStdEven K m⟩
  · have hQ_ss := equivalent_sumSquares_of_nondegenerate_of_two_ne_zero h2 Q hQ hdim
    have hstd_ss := equivalent_sumSquares_of_nondegenerate_of_two_ne_zero h2
      (stdEvenQuadraticForm K m) (nondegenerate_stdEvenQuadraticForm m)
      (Module.finrank_fin_fun K)
    exact hQ_ss.trans hstd_ss.symm

/-- Over an algebraically closed field `K` (of any characteristic), every non-degenerate
quadratic form on a `(2m + 1)`-dimensional vector space is equivalent to
`stdOddQuadraticForm K m 1`. -/
theorem equivalent_stdOddQuadraticForm_of_odd_finrank
    {K : Type u} [Field K] [IsAlgClosed K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) {m : ℕ}
    (hdim : Module.finrank K V = 2 * m + 1) :
    Q.Equivalent (stdOddQuadraticForm K m 1) := by
  by_cases h2 : (2 : K) = 0
  · have hchar2 : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h2)
    let R := Q.polarBilin.ker
    have hR_le : Module.finrank K R ≤ 1 := finrank_ker_polarBilin_le_one Q hQ
    obtain ⟨W, hRW⟩ := Submodule.exists_isCompl R
    have hW_nd : (Q.restrict W).polarBilin.Nondegenerate :=
      nondegenerate_polarBilin_restrict_of_isCompl_ker Q hRW
    have hW_res := QuadraticForm.even_finrank_and_equivalent_hyperbolicSpace (Q.restrict W) hW_nd
      (fun c ↦ Field.exists_sq_add_self_eq_of_isSepClosed c)
    have hsum : Module.finrank K R + Module.finrank K W = Module.finrank K V :=
      Submodule.finrank_add_eq_of_isCompl hRW
    have hR1 : Module.finrank K R = 1 := by
      rcases hW_res.1 with ⟨k, hk⟩
      omega
    have hW_dim : Module.finrank K W = 2 * m := by omega
    have hW_div : Module.finrank K W / 2 = m := by omega
    have hW_eq : (Q.restrict W).Equivalent (QuadraticForm.hyperbolicSpace K m) := by
      rw [hW_div] at hW_res
      exact hW_res.2
    obtain ⟨eW⟩ := hW_eq.symm
    obtain ⟨e₀, he₀⟩ : ∃ x : R, x ≠ 0 := by
      have hpos : 0 < Module.finrank K R := by omega
      exact Module.finrank_pos_iff_exists_ne_zero.mp hpos
    have hQe₀ : Q e₀.1 ≠ 0 := by
      intro hzero
      have hmem : e₀.1 ∈ Q.radical := by
        rw [QuadraticMap.mem_radical_iff']
        refine ⟨hzero, fun y ↦ ?_⟩
        have hp := LinearMap.congr_fun (LinearMap.mem_ker.mp e₀.2) y
        simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
          LinearMap.zero_apply, hzero, sub_zero, sub_eq_zero] at hp
        exact hp
      rw [hQ.radical_eq_bot] at hmem
      exact he₀ (Subtype.ext hmem)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (Q e₀.1) (by decide : 0 < 2)
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide : 2 ≠ 0)] at hc
      exact hQe₀ hc.symm
    let e : R := c⁻¹ • e₀
    have he0 : e ≠ 0 := smul_ne_zero (inv_ne_zero hc0) he₀
    have hQe : Q e.1 = 1 := by
      change Q (c⁻¹ • e₀.1) = 1
      rw [QuadraticMap.map_smul, smul_eq_mul, ← hc, sq]
      field_simp [hc0]
    let fR : K →ₗ[K] R := LinearMap.toSpanSingleton K R e
    have hfR_inj : Function.Injective fR := by
      intro a b hab
      have hsub : (a - b) • e = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact hab
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right he0)
    have hfR_bij : Function.Bijective fR :=
      ⟨hfR_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [Module.finrank_self, hR1])).mp hfR_inj⟩
    let eR : K ≃ₗ[K] R := LinearEquiv.ofBijective fR hfR_bij
    let φ : (Fin (2 * m + 1) → K) ≃ₗ[K] V :=
      (oddCoordEquiv K m).trans
        ((eR.prodCongr eW.toLinearEquiv).trans (Submodule.prodEquivOfIsCompl R W hRW))
    have hφ : ∀ v : Fin (2 * m + 1) → K, Q (φ v) = stdOddQuadraticForm K m 1 v := by
      intro v
      let a : K := v ⟨m, by omega⟩
      let p : (Fin m → K) × (Fin m → K) :=
        (fun i ↦ v ⟨i.1, by omega⟩, fun i ↦ v ⟨2 * m - i.1, by omega⟩)
      have hφv : φ v = a • e.1 + (eW p).1 := by
        change (Submodule.prodEquivOfIsCompl R W hRW) (eR a, eW p) = a • e.1 + (eW p).1
        rw [Submodule.coe_prodEquivOfIsCompl']
        rfl
      rw [hφv]
      have hpol0 : QuadraticMap.polar Q (a • e.1) (eW p).1 = 0 := by
        have hae : a • e.1 ∈ Q.polarBilin.ker := Submodule.smul_mem R a e.2
        have hp := LinearMap.congr_fun (LinearMap.mem_ker.mp hae) (eW p).1
        simpa only [QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply] using hp
      have hadd : Q (a • e.1 + (eW p).1) = Q (a • e.1) + Q (eW p).1 := by
        have hpol_def : Q (a • e.1 + (eW p).1) - Q (a • e.1) - Q (eW p).1 = 0 := hpol0
        linear_combination hpol_def
      rw [hadd, QuadraticMap.map_smul, smul_eq_mul, hQe, mul_one]
      have hQp : Q (eW p).1 = QuadraticForm.hyperbolicSpace K m p := eW.map_app p
      rw [hQp, QuadraticForm.hyperbolicSpace_apply, stdOddQuadraticForm_apply]
      simp only [a, p, one_mul, add_comm]
    let iso : (stdOddQuadraticForm K m 1).IsometryEquiv Q :=
      { toLinearEquiv := φ
        map_app' := hφ }
    exact ⟨iso.symm⟩
  · have hQ_ss := equivalent_sumSquares_of_nondegenerate_of_two_ne_zero h2 Q hQ hdim
    have hstd_ss := equivalent_sumSquares_of_nondegenerate_of_two_ne_zero h2
      (stdOddQuadraticForm K m 1) (nondegenerate_stdOddQuadraticForm m one_ne_zero)
      (Module.finrank_fin_fun K)
    exact hQ_ss.trans hstd_ss.symm

/-- For every non-degenerate quadratic form `Q` on a finite-dimensional vector space of dimension
at least `4` over an algebraically closed field `K` of prime characteristic `p` (covering both
`p = 2` and `p ≠ 2`), the orthogonal group `TauCeti.QuadraticMap.orthogonalGroup Q` is not
acceptable. -/
theorem not_isAcceptable_orthogonalGroup_of_nondegenerate
    {K : Type u} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) (hn : 4 ≤ Module.finrank K V) :
    ¬ IsAcceptable (TauCeti.QuadraticMap.orthogonalGroup Q) := by
  rcases Nat.even_or_odd (Module.finrank K V) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hdim : Module.finrank K V = 2 * m := by omega
    have hm2 : 2 ≤ m := by omega
    obtain ⟨e⟩ := equivalent_stdEvenQuadraticForm_of_even_finrank Q hQ hdim
    rw [isAcceptable_iff_of_mulEquiv e.orthogonalGroupCongr]
    exact not_isAcceptable_evenOrthogonal hm2
  · have hm2 : 2 ≤ m := by omega
    obtain ⟨e⟩ := equivalent_stdOddQuadraticForm_of_odd_finrank Q hQ hm
    rw [isAcceptable_iff_of_mulEquiv e.orthogonalGroupCongr]
    exact not_isAcceptable_oddOrthogonal 1 hm2

end MainClassification

end Papers.arxiv_2303_01133
