module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuni Iwamasa, "Characterizations of the set
   of integer points in an integral bisubmodular polyhedron", arXiv:2303.06320 (v1),
   https://arxiv.org/abs/2303.06320v1. Original paper copyright (c) 2023 Yuni Iwamasa, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2303_06320.Bisubmodular

import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Tangent Cone Characterization for Bisubmodular Polyhedra

Formalization of the tangent cone characterization for bisubmodular polyhedra from Yuni Iwamasa,
*Characterizations of the set of integer points in an integral bisubmodular polyhedron*
(`arXiv:2303.06320v1`, Section 2):

1. **Positive-ray criterion**: `exists_pos_smul_mem_bisubmodularPolyhedron_iff` shows that
   `p + ε • d ∈ P(f)` for some `ε > 0` iff `d ⬝ᵥ x ≤ 0` for every active sign vector `x`.
2. **Polar cone representation**: `polyTangentCone_bisubmodularPolyhedron_eq_polarActive` identifies
   `polyTangentCone (bisubmodularPolyhedron f) p` with the polar cone of `activeSignSet f p`.
3. **Root-direction generation**: `polyTangentCone_bisubmodularPolyhedron_eq`
   proves that the tangent cone of `P(f)` at `p ∈ P(f)` equals the conic hull of the feasible
   step directions in `rootStepSet V`, via finite cone duality and greedy active-constraint
   leveling.

## Main declarations

- `Papers.arxiv_2303_06320.exists_pos_smul_mem_bisubmodularPolyhedron_iff`.
- `Papers.arxiv_2303_06320.polyTangentCone_bisubmodularPolyhedron_eq_polarActive`.
- `Papers.arxiv_2303_06320.polyTangentCone_bisubmodularPolyhedron_eq`.

## Source correspondence

- `arXiv:2303.06320v1`, Section 2 (`\label{lem:cone}`, lines 279–283):
  `Papers.arxiv_2303_06320.polyTangentCone_bisubmodularPolyhedron_eq`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_06320

open Combinatorics

section TangentCone

variable {V : Type*} [Fintype V]

/-- A direction `d` admits a positive step `p + ε • d ∈ P(f)` from `p ∈ P(f)` iff `d` pairs
nonpositively with every active sign vector at `p`. -/
theorem exists_pos_smul_mem_bisubmodularPolyhedron_iff {f : (V → SignType) → WithTop ℝ}
    {p : V → ℝ} (hp : p ∈ bisubmodularPolyhedron f) {d : V → ℝ} :
    (∃ ε : ℝ, 0 < ε ∧ p + ε • d ∈ bisubmodularPolyhedron f) ↔
      ∀ x ∈ activeSignSet f p, d ⬝ᵥ signVecReal x ≤ 0 := by
  classical
  constructor
  · rintro ⟨ε, hε, hmem⟩ x hx
    have hle := mem_bisubmodularPolyhedron_iff.mp hmem x
    have hact : ((p ⬝ᵥ signVecReal x : ℝ) : WithTop ℝ) = f x :=
      mem_activeSignSet_iff.mp hx
    rw [← hact, WithTop.coe_le_coe, add_dotProduct, smul_dotProduct, smul_eq_mul] at hle
    have hmul : ε * (d ⬝ᵥ signVecReal x) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hmul hε
  · intro hact
    let S : Finset (V → SignType) := Finset.univ.filter fun x ↦
      ((p ⬝ᵥ signVecReal x : ℝ) : WithTop ℝ) < f x ∧ 0 < d ⬝ᵥ signVecReal x ∧ f x ≠ ⊤
    by_cases hS : S.Nonempty
    · let gap : (V → SignType) → ℝ := fun x ↦ match f x with
        | ⊤ => 1
        | (c : ℝ) => (c - p ⬝ᵥ signVecReal x) / (d ⬝ᵥ signVecReal x)
      obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := S.exists_min_image gap hS
      have hgap_pos : ∀ x ∈ S, 0 < gap x := fun x hx ↦ by
        have hxf := (Finset.mem_filter.mp hx).2
        cases hfx_eq : f x with
        | top => exact absurd hfx_eq hxf.2.2
        | coe c =>
          have hlt : p ⬝ᵥ signVecReal x < c := by
            simpa [hfx_eq, WithTop.coe_lt_coe] using hxf.1
          simp only [gap, hfx_eq]
          exact div_pos (sub_pos.mpr hlt) hxf.2.1
      let ε : ℝ := gap x₀
      have hε_pos : 0 < ε := hgap_pos x₀ hx₀_mem
      refine ⟨ε, hε_pos, mem_bisubmodularPolyhedron_iff.mpr fun x ↦ ?_⟩
      cases hfx : f x with
      | top => exact le_top
      | coe c =>
        rw [WithTop.coe_le_coe, add_dotProduct, smul_dotProduct, smul_eq_mul]
        have hpx : p ⬝ᵥ signVecReal x ≤ c := by
          simpa [hfx, WithTop.coe_le_coe] using mem_bisubmodularPolyhedron_iff.mp hp x
        rcases eq_or_lt_of_le hpx with heq | hlt
        · have hxA : x ∈ activeSignSet f p := by rw [mem_activeSignSet_iff, hfx, heq]
          have hd_le := hact x hxA
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hε_pos.le hd_le]
        · by_cases hd_pos : 0 < d ⬝ᵥ signVecReal x
          · have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x,
              by simpa [hfx, WithTop.coe_lt_coe] using hlt, hd_pos, by simp [hfx]⟩
            have hle_gap : ε ≤ (c - p ⬝ᵥ signVecReal x) / (d ⬝ᵥ signVecReal x) := by
              simpa [ε, gap, hfx] using hx₀_min x hxS
            have hmul := (le_div_iff₀ hd_pos).mp hle_gap
            linarith
          · have hd_le : d ⬝ᵥ signVecReal x ≤ 0 := not_lt.mp hd_pos
            nlinarith [mul_nonneg hε_pos.le (neg_nonneg.mpr hd_le)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨1, one_pos, mem_bisubmodularPolyhedron_iff.mpr fun x ↦ ?_⟩
      cases hfx : f x with
      | top => exact le_top
      | coe c =>
        rw [WithTop.coe_le_coe, add_dotProduct, one_smul]
        have hpx : p ⬝ᵥ signVecReal x ≤ c := by
          simpa [hfx, WithTop.coe_le_coe] using mem_bisubmodularPolyhedron_iff.mp hp x
        rcases eq_or_lt_of_le hpx with heq | hlt
        · have hxA : x ∈ activeSignSet f p := by rw [mem_activeSignSet_iff, hfx, heq]
          linarith [hact x hxA]
        · have hnotS : x ∉ S := by rw [hS]; exact Finset.notMem_empty x
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hfx, WithTop.coe_lt_coe,
            ne_eq, WithTop.coe_ne_top, not_false_eq_true, and_true, not_and] at hnotS
          have hd_le : d ⬝ᵥ signVecReal x ≤ 0 := not_lt.mp (hnotS hlt)
          linarith

omit [Fintype V] in
private lemma vecSqcup_signVecLe_of_signVecLe {a b z : V → SignType}
    (ha : SignVecLe a z) (hb : SignVecLe b z) :
    SignVecLe (vecSqcup a b) z ∧
      (∀ u, a u ≠ 0 → vecSqcup a b u = a u) ∧
      (∀ u, b u ≠ 0 → vecSqcup a b u = b u) := by
  rw [signVecLe_iff_forall] at ha hb
  refine ⟨signVecLe_iff_forall.mpr fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · by_cases hau : a u = 0
    · simp only [vecSqcup_apply, hau, signSqcup_zero_left] at hu ⊢
      exact hb u hu
    · by_cases hbu : b u = 0
      · simp only [vecSqcup_apply, hbu, signSqcup_zero_right] at hu ⊢
        exact ha u hau
      · have hab : a u = b u := (ha u hau).trans (hb u hbu).symm
        rw [vecSqcup_apply, signSqcup_def, ite_eq_right hau, ite_eq_right hbu,
          ite_eq_left hab]
        exact ha u hau
  · by_cases hbu : b u = 0
    · simp [vecSqcup_apply, hbu]
    · have hab : a u = b u := (ha u hu).trans (hb u hbu).symm
      rw [vecSqcup_apply, signSqcup_def, ite_eq_right hu, ite_eq_right hbu,
        ite_eq_left hab]
  · by_cases hau : a u = 0
    · simp [vecSqcup_apply, hau]
    · have hab : a u = b u := (ha u hau).trans (hb u hu).symm
      rw [vecSqcup_apply, signSqcup_def, ite_eq_right hau, ite_eq_right hu,
        ite_eq_left hab, hab]

private lemma fold_vecSqcup_mem_active {f : (V → SignType) → WithTop ℝ}
    (hf : IsBisubmodular f) {p : V → ℝ} (hp : p ∈ bisubmodularPolyhedron f)
    (z : V → SignType) (hne : (Finset.univ.filter fun u ↦ z u ≠ 0).Nonempty)
    (hdep : ∀ u, z u ≠ 0 →
      depSign f p u (z u) ∈ activeSignSet f p ∧
        depSign f p u (z u) u = z u ∧
        SignVecLe (depSign f p u (z u)) z) :
    z ∈ activeSignSet f p := by
  classical
  let U : Finset V := Finset.univ.filter fun u ↦ z u ≠ 0
  let l : List V := U.toList
  have hl_mem : ∀ u ∈ l, u ∈ U := fun u hu ↦ Finset.mem_toList.mp hu
  have hU_mem : ∀ u, z u ≠ 0 → u ∈ l := fun u hu ↦
    Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
  cases hl_cases : l with
  | nil =>
    obtain ⟨u, hu⟩ := hne
    have hlu : u ∈ l := Finset.mem_toList.mpr hu
    simp [hl_cases] at hlu
  | cons u₀ t =>
    have hu₀ : z u₀ ≠ 0 := (Finset.mem_filter.mp (hl_mem u₀ (hl_cases ▸ List.mem_cons_self))).2
    have ht : ∀ u ∈ t, z u ≠ 0 := fun u hu ↦
      (Finset.mem_filter.mp (hl_mem u (hl_cases ▸ List.mem_cons_of_mem u₀ hu))).2
    have hfold : ∀ (a : V → SignType) (s : List V),
        a ∈ activeSignSet f p → SignVecLe a z → (∀ u ∈ s, z u ≠ 0) →
        let res := s.foldl (fun acc v ↦ vecSqcup acc (depSign f p v (z v))) a
        res ∈ activeSignSet f p ∧ SignVecLe res z ∧
          (∀ v, a v ≠ 0 → res v = a v) ∧ (∀ v ∈ s, res v = z v) := by
      intro a s ha hle hs
      induction s generalizing a with
      | nil => exact ⟨ha, hle, fun _ _ ↦ rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
      | cons v s ih =>
        have hv : z v ≠ 0 := hs v List.mem_cons_self
        have hdv := hdep v hv
        have hcup := vecSqcup_signVecLe_of_signVecLe hle hdv.2.2
        have ih' := ih (vecSqcup a (depSign f p v (z v)))
          (vecSqcup_mem_activeSignSet hf hp ha hdv.1) hcup.1
          fun w hw ↦ hs w (List.mem_cons_of_mem v hw)
        refine ⟨ih'.1, ih'.2.1, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
        · rw [List.foldl_cons]
          have h1 := ih'.2.2.1 w (by rw [hcup.2.1 w hw]; exact hw)
          rw [h1, hcup.2.1 w hw]
        · rw [List.foldl_cons]
          rcases List.mem_cons.mp hw with rfl | hws
          · have hdv_ne : vecSqcup a (depSign f p w (z w)) w ≠ 0 := by
              rw [hcup.2.2 w (by rw [hdv.2.1]; exact hv), hdv.2.1]; exact hv
            rw [ih'.2.2.1 w hdv_ne, hcup.2.2 w (by rw [hdv.2.1]; exact hv), hdv.2.1]
          · exact ih'.2.2.2 w hws
    have hd0 := hdep u₀ hu₀
    have hres := hfold (depSign f p u₀ (z u₀)) t hd0.1 hd0.2.2 ht
    have heq : t.foldl (fun acc v ↦ vecSqcup acc (depSign f p v (z v)))
        (depSign f p u₀ (z u₀)) = z := by
      ext u
      by_cases hzu : z u = 0
      · rw [hzu]
        by_contra hne0
        have hle := (signVecLe_iff_forall.mp hres.2.1) u hne0
        exact hne0 (hle.trans hzu)
      · have hlu : u ∈ u₀ :: t := hl_cases ▸ hU_mem u hzu
        rcases List.mem_cons.mp hlu with rfl | hut
        · rw [hres.2.2.1 u (by rw [hd0.2.1]; exact hzu), hd0.2.1]
        · exact hres.2.2.2 u hut
    exact heq ▸ hres.1

private lemma dotProduct_intCast_single_real [DecidableEq V]
    (u : V) (a : ℤ) (y : V → ℝ) :
    Pi.intCastAddMonoidHom V (Pi.single u a) ⬝ᵥ y = (a : ℝ) * y u := by
  simp only [dotProduct, Pi.intCastAddMonoidHom_apply]
  rw [Finset.sum_eq_single u (fun w _ hwu ↦ by simp [Pi.single_eq_of_ne hwu])
    (fun hu ↦ absurd (Finset.mem_univ u) hu), Pi.single_eq_same]

private lemma dotProduct_intCast_single_add_single_real [DecidableEq V]
    (u v : V) (a b : ℤ) (y : V → ℝ) :
    Pi.intCastAddMonoidHom V (Pi.single u a + Pi.single v b) ⬝ᵥ y =
      (a : ℝ) * y u + (b : ℝ) * y v := by
  rw [map_add, add_dotProduct, dotProduct_intCast_single_real, dotProduct_intCast_single_real]

private lemma signType_real_mul_self_of_ne_zero {s : SignType} (hs : s ≠ 0) :
    (s : ℝ) * (s : ℝ) = 1 := by
  cases s <;> simp_all

private lemma signType_real_mul_le_one (a b : SignType) : (a : ℝ) * (b : ℝ) ≤ 1 := by
  cases a <;> cases b <;> norm_num

private lemma signType_real_neg_mul_nonpos_of_ne_neg {a b : SignType} (ha : a ≠ 0)
    (hne : b ≠ -a) : -((a : ℝ) * (b : ℝ)) ≤ 0 := by
  cases a <;> cases b <;> simp_all

private lemma signType_real_mul_le_zero_of_ne {a b : SignType} (ha : a ≠ 0) (hne : b ≠ a) :
    (a : ℝ) * (b : ℝ) ≤ 0 := by
  cases a <;> cases b <;> simp_all

private lemma signType_eq_neg_of_ne {a b : SignType} (ha : a ≠ 0) (hb : b ≠ 0) (hne : a ≠ b) :
    a = -b := by
  cases a <;> cases b <;> simp_all

private lemma abs_signType_real_eq_one {s : SignType} (hs : s ≠ 0) : |(s : ℝ)| = 1 := by
  cases s <;> simp_all

private lemma signType_int_mem_neg_one_one {s : SignType} (hs : s ≠ 0) :
    (s : ℤ) ∈ ({-1, 1} : Set ℤ) := by
  cases s <;> simp_all

private lemma w_mem_cone_activeSignSet {f : (V → SignType) → WithTop ℝ} (hf : IsBisubmodular f)
    {p : V → ℝ} (hp : p ∈ bisubmodularPolyhedron f) (w : V → ℝ)
    (hw : ∀ α ∈ rootStepSet V,
      (∀ x ∈ activeSignSet f p, Pi.intCastAddMonoidHom V α ⬝ᵥ signVecReal x ≤ 0) →
      w ⬝ᵥ Pi.intCastAddMonoidHom V α ≤ 0) :
    w ∈ PointedCone.hull ℝ (signVecReal '' activeSignSet f p) := by
  classical
  let nzCard : (V → ℝ) → ℕ := fun v ↦ ((Finset.univ.image fun u ↦ |v u|).erase 0).card
  have hstrong : ∀ k : ℕ, ∀ v : V → ℝ, nzCard v = k →
      (∀ α ∈ rootStepSet V,
        (∀ x ∈ activeSignSet f p, Pi.intCastAddMonoidHom V α ⬝ᵥ signVecReal x ≤ 0) →
        v ⬝ᵥ Pi.intCastAddMonoidHom V α ≤ 0) →
      v ∈ PointedCone.hull ℝ (signVecReal '' activeSignSet f p) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hcard hv
      let S : Finset ℝ := (Finset.univ.image fun u : V ↦ |v u|).erase 0
      by_cases hS : S.Nonempty
      · let M : ℝ := S.max' hS
        have hM_mem : M ∈ S := Finset.max'_mem S hS
        have hM_ne : M ≠ 0 := (Finset.mem_erase.mp hM_mem).1
        have hM_le_all : ∀ u : V, |v u| ≤ M := fun u ↦ by
          by_cases hu0 : |v u| = 0
          · rw [hu0]
            obtain ⟨m0, hm0⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hM_mem).2
            rw [← hm0.2]; exact abs_nonneg _
          · exact Finset.le_max' S |v u| (Finset.mem_erase.mpr
              ⟨hu0, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩)
        have hM_pos : 0 < M := lt_of_le_of_ne
          (by obtain ⟨u0, _, hu0⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hM_mem).2
              rw [← hu0]; exact abs_nonneg _) hM_ne.symm
        let M' : ℝ := if h' : (S.erase M).Nonempty then (S.erase M).max' h' else 0
        have hM'_nonneg : 0 ≤ M' := by
          dsimp [M']; split_ifs with h'
          · obtain ⟨x0, hx0⟩ := Finset.mem_image.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.max'_mem _ h')).2).2
            rw [← hx0.2]; exact abs_nonneg _
          · exact le_rfl
        have hM'_lt : M' < M := by
          dsimp [M']; split_ifs with h'
          · exact lt_of_le_of_ne
              (Finset.le_max' S _ (Finset.mem_erase.mp (Finset.max'_mem _ h')).2)
              (Finset.mem_erase.mp (Finset.max'_mem _ h')).1
          · exact hM_pos
        have h_le_M' : ∀ u : V, |v u| < M → |v u| ≤ M' := fun u hu ↦ by
          by_cases hu0 : |v u| = 0
          · simpa [hu0] using hM'_nonneg
          · have hmem : |v u| ∈ S.erase M := Finset.mem_erase.mpr ⟨hu.ne,
              Finset.mem_erase.mpr ⟨hu0, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩⟩
            dsimp [M']
            split_ifs with h'
            · exact Finset.le_max' _ _ hmem
            · exact absurd ⟨|v u|, hmem⟩ h'
        let z : V → SignType := fun u ↦ if |v u| = M then SignType.sign (v u) else 0
        have hz_ne_iff : ∀ u : V, z u ≠ 0 ↔ |v u| = M := fun u ↦ by
          dsimp [z]; split_ifs with h
          · simp only [sign_eq_zero_iff]
            exact ⟨fun _ ↦ h, fun _ hv0 ↦ by rw [hv0, abs_zero] at h; exact hM_pos.ne h⟩
          · simp [h]
        have hz_mul : ∀ u : V, z u ≠ 0 → (z u : ℝ) * v u = M := fun u hu ↦ by
          have hvu : |v u| = M := (hz_ne_iff u).mp hu
          simp only [z, hvu, ↓reduceIte]
          rw [sign_mul_self, hvu]
        have hz_val : ∀ u : V, z u ≠ 0 → v u = (z u : ℝ) * M := fun u hu ↦ by
          have hm := hz_mul u hu
          have hsq := signType_real_mul_self_of_ne_zero hu
          calc v u = ((z u : ℝ) * (z u : ℝ)) * v u := by rw [hsq, one_mul]
            _ = (z u : ℝ) * ((z u : ℝ) * v u) := mul_assoc _ _ _
            _ = (z u : ℝ) * M := by rw [hm]
        have hz_nonempty : (Finset.univ.filter fun u : V ↦ z u ≠ 0).Nonempty := by
          obtain ⟨u0, _, hu0⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hM_mem).2
          exact ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ u0, (hz_ne_iff u0).mpr hu0⟩⟩
        have hdep_ne : ∀ u : V, z u ≠ 0 → {x ∈ activeSignSet f p | x u = z u}.Nonempty := by
          intro u hzu
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty] at hempty
          let α : V → ℤ := Pi.single u (z u : ℤ)
          have hα_root : α ∈ rootStepSet V :=
            single_mem_rootStepSet u (signType_int_mem_neg_one_one hzu)
          have hα_dual : ∀ x ∈ activeSignSet f p,
              Pi.intCastAddMonoidHom V α ⬝ᵥ signVecReal x ≤ 0 := fun x hx ↦ by
            have hxu : x u ≠ z u := fun heq ↦ by
              have hmem : x ∈ (∅ : Set (V → SignType)) := hempty ▸ ⟨hx, heq⟩
              exact hmem
            rw [show α = Pi.single u (z u : ℤ) from rfl, dotProduct_intCast_single_real,
              signVecReal_apply, SignType.intCast_cast]
            exact signType_real_mul_le_zero_of_ne hzu hxu
          have hv_le := hv α hα_root hα_dual
          have hv_eq : v ⬝ᵥ Pi.intCastAddMonoidHom V α = M := by
            rw [dotProduct_comm, show α = Pi.single u (z u : ℤ) from rfl,
              dotProduct_intCast_single_real, SignType.intCast_cast]
            exact hz_mul u hzu
          linarith
        have hdep_le : ∀ u : V, z u ≠ 0 → SignVecLe (depSign f p u (z u)) z := by
          intro u hzu
          let d := depSign f p u (z u)
          have hd_mem := depSign_mem_activeSignSet_of_nonempty hf hp (hdep_ne u hzu)
          by_contra hnot
          rw [signVecLe_iff_forall] at hnot
          push Not at hnot
          obtain ⟨v0, hv0_ne, hv0_neq⟩ := hnot
          have hvu : v0 ≠ u := fun h ↦ by subst h; exact hv0_neq hd_mem.2
          let sv : SignType := d v0
          let α : V → ℤ := Pi.single u (z u : ℤ) + Pi.single v0 (-(sv : ℤ))
          have hα_root : α ∈ rootStepSet V := single_add_single_mem_rootStepSet hvu.symm
            (signType_int_mem_neg_one_one hzu)
            (by simpa [SignType.coe_neg] using
              signType_int_mem_neg_one_one (mt SignType.neg_eq_zero_iff.mp hv0_ne))
          have hα_dual : ∀ x ∈ activeSignSet f p,
              Pi.intCastAddMonoidHom V α ⬝ᵥ signVecReal x ≤ 0 := fun x hx ↦ by
            have hdot : Pi.intCastAddMonoidHom V α ⬝ᵥ signVecReal x =
                (z u : ℝ) * (x u : ℝ) - (sv : ℝ) * (x v0 : ℝ) := by
              rw [show α = Pi.single u (z u : ℤ) + Pi.single v0 (-(sv : ℤ)) from rfl,
                dotProduct_intCast_single_add_single_real, signVecReal_apply, signVecReal_apply,
                Int.cast_neg, SignType.intCast_cast, SignType.intCast_cast]
              ring
            rw [hdot]
            rcases eq_or_ne (x u) (z u) with hxu_eq | hxu_ne
            · have hle := signVecLe_iff_forall.mp (depSign_signVecLe_of_mem hx hxu_eq) v0 hv0_ne
              have hxv0 : x v0 = sv := hle.symm
              rw [hxu_eq, hxv0, signType_real_mul_self_of_ne_zero hzu,
                signType_real_mul_self_of_ne_zero hv0_ne, sub_self]
            · rcases eq_or_ne (x u) 0 with hxu | hxu
              · rw [hxu, SignType.coe_zero, mul_zero, zero_sub]
                have hx_not_neg : x v0 ≠ -sv := by
                  intro hxv
                  have hcup := vecSqcup_mem_activeSignSet hf hp hd_mem.1 hx
                  have hcup_u : vecSqcup d x u = z u := by
                    rw [vecSqcup_apply, hxu, signSqcup_zero_right]
                    exact hd_mem.2
                  have hcup_v0 : vecSqcup d x v0 = 0 := by
                    rw [vecSqcup_apply, hxv]
                    exact signSqcup_neg_self sv
                  have hle :=
                    signVecLe_iff_forall.mp (depSign_signVecLe_of_mem hcup hcup_u) v0 hv0_ne
                  rw [hcup_v0] at hle
                  exact hv0_ne hle
                exact signType_real_neg_mul_nonpos_of_ne_neg hv0_ne hx_not_neg
              · have hx_neg : x u = -z u := signType_eq_neg_of_ne hxu hzu hxu_ne
                rw [hx_neg, SignType.coe_neg, mul_neg, signType_real_mul_self_of_ne_zero hzu]
                have h1 := signType_real_mul_le_one (-sv) (x v0)
                simp only [SignType.coe_neg] at h1
                linarith
          have hv_le := hv α hα_root hα_dual
          have hv_eq : v ⬝ᵥ Pi.intCastAddMonoidHom V α = M - (sv : ℝ) * v v0 := by
            rw [dotProduct_comm,
              show α = Pi.single u (z u : ℤ) + Pi.single v0 (-(sv : ℤ)) from rfl,
              dotProduct_intCast_single_add_single_real, Int.cast_neg, SignType.intCast_cast,
              SignType.intCast_cast]
            have hzuM : v u * (z u : ℝ) = M := by rw [mul_comm]; exact hz_mul u hzu
            linarith
          have hsv_lt : (sv : ℝ) * v v0 < M := by
            have habs_sv : |(sv : ℝ)| = 1 := abs_signType_real_eq_one hv0_ne
            have hle_abs : (sv : ℝ) * v v0 ≤ M := by
              calc (sv : ℝ) * v v0 ≤ |(sv : ℝ) * v v0| := le_abs_self _
                _ = |(sv : ℝ)| * |v v0| := abs_mul _ _
                _ = |v v0| := by rw [habs_sv, one_mul]
                _ ≤ M := hM_le_all v0
            refine lt_of_le_of_ne hle_abs fun heq ↦ ?_
            have hvv0_abs : |v v0| = M := by
              apply le_antisymm (hM_le_all v0)
              calc M = (sv : ℝ) * v v0 := heq.symm
                _ ≤ |(sv : ℝ) * v v0| := le_abs_self _
                _ = |v v0| := by rw [abs_mul, habs_sv, one_mul]
            have hsign : SignType.sign (v v0) = sv := by
              cases hsv : sv with
              | zero => exact absurd hsv hv0_ne
              | pos =>
                have hpos : 0 < v v0 := by
                  have h1 : (1 : ℝ) * v v0 = M := by simpa [hsv] using heq
                  linarith
                exact sign_pos hpos
              | neg =>
                have hneg : v v0 < 0 := by
                  have h1 : (-1 : ℝ) * v v0 = M := by simpa [hsv] using heq
                  linarith
                exact sign_neg hneg
            have hzv0 : z v0 = sv := by simp [z, hvv0_abs, hsign]
            exact hv0_neq hzv0.symm
          linarith
        have hz_act : z ∈ activeSignSet f p :=
          fold_vecSqcup_mem_active hf hp z hz_nonempty fun u hu ↦
            ⟨(depSign_mem_activeSignSet_of_nonempty hf hp (hdep_ne u hu)).1,
              (depSign_mem_activeSignSet_of_nonempty hf hp (hdep_ne u hu)).2, hdep_le u hu⟩
        let v' : V → ℝ := v - (M - M') • signVecReal z
        have hv'_coord : ∀ u : V, (|v u| = M → v' u = (z u : ℝ) * M') ∧
            (|v u| < M → v' u = v u) := fun u ↦ by
          constructor
          · intro huM
            have hzu : z u ≠ 0 := (hz_ne_iff u).mpr huM
            simp only [v', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, signVecReal_apply]
            rw [hz_val u hzu]; ring
          · intro hu_lt
            have hzu : z u = 0 := by by_contra hne; exact hu_lt.ne ((hz_ne_iff u).mp hne)
            simp [v', hzu]
        have hv'_abs_le : ∀ u : V, |v' u| ≤ M' := fun u ↦ by
          rcases lt_or_eq_of_le (hM_le_all u) with hlt | heq
          · rw [(hv'_coord u).2 hlt]; exact h_le_M' u hlt
          · rw [(hv'_coord u).1 heq, abs_mul, abs_of_nonneg hM'_nonneg]
            have hzu : z u ≠ 0 := (hz_ne_iff u).mpr heq
            rw [abs_signType_real_eq_one hzu, one_mul]
        have hv'_card_lt : nzCard v' < k := by
          have hsub : ((Finset.univ.image fun u : V ↦ |v' u|).erase 0) ⊆ S.erase M := by
            intro r hr
            obtain ⟨hr0, hr_img⟩ := Finset.mem_erase.mp hr
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hr_img
            have hne_M : |v' u| ≠ M := (lt_of_le_of_lt (hv'_abs_le u) hM'_lt).ne
            refine Finset.mem_erase.mpr ⟨hne_M, ?_⟩
            rcases lt_or_eq_of_le (hM_le_all u) with hlt | heq
            · rw [(hv'_coord u).2 hlt] at hr0 ⊢
              exact Finset.mem_erase.mpr ⟨hr0, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
            · have hv'u_abs : |v' u| = M' := by
                rw [(hv'_coord u).1 heq, abs_mul, abs_of_nonneg hM'_nonneg]
                have hzu : z u ≠ 0 := (hz_ne_iff u).mpr heq
                rw [abs_signType_real_eq_one hzu, one_mul]
              rw [hv'u_abs] at hr0 ⊢
              have hne_em : (S.erase M).Nonempty := by
                by_contra hnot
                have hM'0 : M' = 0 := by simp [M', hnot]
                exact hr0 hM'0
              have hmem_er : M' ∈ S.erase M := by
                simpa [M', hne_em] using Finset.max'_mem (S.erase M) hne_em
              exact (Finset.mem_erase.mp hmem_er).2
          have hle_er := Finset.card_le_card hsub
          have hlt_S : (S.erase M).card < S.card := Finset.card_erase_lt_of_mem hM_mem
          change ((Finset.univ.image fun u : V ↦ |v' u|).erase 0).card < k
          rw [← hcard]
          exact hle_er.trans_lt hlt_S
        have hv'_dual : ∀ α ∈ rootStepSet V,
            (∀ x ∈ activeSignSet f p, Pi.intCastAddMonoidHom V α ⬝ᵥ signVecReal x ≤ 0) →
            v' ⬝ᵥ Pi.intCastAddMonoidHom V α ≤ 0 := by
          intro α hα_root hα_dual
          have hαz : Pi.intCastAddMonoidHom V α ⬝ᵥ signVecReal z ≤ 0 := hα_dual z hz_act
          rcases eq_or_lt_of_le hαz with heq0 | hlt0
          · have hdot : v' ⬝ᵥ Pi.intCastAddMonoidHom V α = v ⬝ᵥ Pi.intCastAddMonoidHom V α := by
              simp only [v', sub_dotProduct, smul_dotProduct, smul_eq_mul]
              rw [dotProduct_comm (signVecReal z), heq0, mul_zero, sub_zero]
            rw [hdot]
            exact hv α hα_root hα_dual
          · have hsum_int : ∑ u : V, α u * (z u : ℤ) < 0 := by
              have hreal : (∑ u : V, ((α u * (z u : ℤ) : ℤ) : ℝ)) < 0 := by
                simpa [dotProduct, Pi.intCastAddMonoidHom_apply, signVecReal_apply,
                  SignType.intCast_cast] using hlt0
              exact_mod_cast hreal
            have hex_neg : ∃ u₀ : V, α u₀ * (z u₀ : ℤ) < 0 := by
              by_contra hnone
              push Not at hnone
              exact hsum_int.not_ge (Finset.sum_nonneg fun u _ ↦ hnone u)
            obtain ⟨u₀, hu₀_neg⟩ := hex_neg
            have hu₀_abs : (α u₀).natAbs = 1 ∧ z u₀ ≠ 0 ∧ (α u₀ : ℝ) * (z u₀ : ℝ) = -1 := by
              have hαu := (mem_rootStepSet_iff.mp hα_root).1 u₀
              rcases hαu with hα1 | hα0 | hαp
              · rw [hα1] at hu₀_neg ⊢
                cases hz0 : z u₀ <;> simp_all
              · simp [hα0] at hu₀_neg
              · rw [hαp] at hu₀_neg ⊢
                cases hz0 : z u₀ <;> simp_all
            have hu₀_M : |v u₀| = M := (hz_ne_iff u₀).mp hu₀_abs.2.1
            have hv'_u0 : v' u₀ * (Pi.intCastAddMonoidHom V α u₀) = -M' := by
              rw [(hv'_coord u₀).1 hu₀_M, Pi.intCastAddMonoidHom_apply]
              calc (z u₀ : ℝ) * M' * (α u₀ : ℝ)
                  = ((α u₀ : ℝ) * (z u₀ : ℝ)) * M' := by ring
                _ = (-1 : ℝ) * M' := by rw [hu₀_abs.2.2]
                _ = -M' := by ring
            have hrest_le : ∑ u ∈ Finset.univ.erase u₀,
                v' u * (Pi.intCastAddMonoidHom V α u) ≤ M' := by
              calc ∑ u ∈ Finset.univ.erase u₀, v' u * (Pi.intCastAddMonoidHom V α u)
                  ≤ ∑ u ∈ Finset.univ.erase u₀, |v' u * (Pi.intCastAddMonoidHom V α u)| :=
                    Finset.sum_le_sum fun u _ ↦ le_abs_self _
                _ = ∑ u ∈ Finset.univ.erase u₀, |v' u| * ((α u).natAbs : ℝ) :=
                    Finset.sum_congr rfl fun u _ ↦ by
                      rw [abs_mul, Pi.intCastAddMonoidHom_apply, ← Int.cast_abs,
                        Int.abs_eq_natAbs, Int.cast_natCast]
                _ ≤ ∑ u ∈ Finset.univ.erase u₀, M' * ((α u).natAbs : ℝ) :=
                    Finset.sum_le_sum fun u _ ↦
                      mul_le_mul_of_nonneg_right (hv'_abs_le u) (Nat.cast_nonneg _)
                _ = M' * ((∑ u ∈ Finset.univ.erase u₀, (α u).natAbs : ℕ) : ℝ) := by
                    rw [← Finset.mul_sum]; push_cast; rfl
                _ ≤ M' * (1 : ℝ) := by
                    have hsum_er : ∑ u ∈ Finset.univ.erase u₀, (α u).natAbs ≤ 1 := by
                      have hsplit := Finset.add_sum_erase Finset.univ (fun u ↦ (α u).natAbs)
                        (Finset.mem_univ u₀)
                      have hnorm := l1NormInt_eq_one_or_two_of_mem_rootStepSet hα_root
                      rw [l1NormInt_def] at hnorm
                      omega
                    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hsum_er) hM'_nonneg
                _ = M' := mul_one M'
            calc v' ⬝ᵥ Pi.intCastAddMonoidHom V α
                = v' u₀ * (Pi.intCastAddMonoidHom V α u₀) +
                    ∑ u ∈ Finset.univ.erase u₀, v' u * (Pi.intCastAddMonoidHom V α u) :=
                  (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀)).symm
              _ ≤ -M' + M' := add_le_add hv'_u0.le hrest_le
              _ = 0 := neg_add_cancel M'
        have hv'_mem := ih (nzCard v') hv'_card_lt v' rfl hv'_dual
        have hz_cone : (M - M') • signVecReal z ∈ PointedCone.hull ℝ
            (signVecReal '' activeSignSet f p) :=
          (PointedCone.hull ℝ (signVecReal '' activeSignSet f p)).smul_mem
            (sub_nonneg.mpr hM'_lt.le) (PointedCone.subset_hull ⟨z, hz_act, rfl⟩)
        have hv_eq : v = v' + (M - M') • signVecReal z := by simp [v']
        rw [hv_eq]
        exact (PointedCone.hull ℝ (signVecReal '' activeSignSet f p)).add_mem hv'_mem hz_cone
      · have hv0 : v = 0 := by
          ext u
          by_contra hne0
          exact hS ⟨|v u|, Finset.mem_erase.mpr
            ⟨abs_ne_zero.mpr hne0, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩⟩
        rw [hv0]
        exact (PointedCone.hull ℝ (signVecReal '' activeSignSet f p)).zero_mem
  exact hstrong (nzCard w) w rfl hw

/-- Polar-cone characterization of the tangent cone of a bisubmodular polyhedron at `p ∈ P(f)`:
`polyTangentCone (bisubmodularPolyhedron f) p = {d | ∀ x ∈ activeSignSet f p, d ⬝ᵥ x ≤ 0}`. -/
theorem polyTangentCone_bisubmodularPolyhedron_eq_polarActive
    {f : (V → SignType) → WithTop ℝ}
    {p : V → ℝ} (hp : p ∈ bisubmodularPolyhedron f) :
    polyTangentCone (bisubmodularPolyhedron f) p =
      {d : V → ℝ | ∀ x ∈ activeSignSet f p, d ⬝ᵥ signVecReal x ≤ 0} := by
  ext d
  rw [mem_polyTangentCone_iff_exists_pos_smul (convex_bisubmodularPolyhedron f) hp,
    exists_pos_smul_mem_bisubmodularPolyhedron_iff hp]
  exact Iff.rfl

/-- Tangent-cone characterization: for a bisubmodular function `f` and `p ∈ P(f)`, the tangent
cone of `P(f)` at `p` coincides with the conic hull of the feasible directions in `rootStepSet V`.
-/
theorem polyTangentCone_bisubmodularPolyhedron_eq {f : (V → SignType) → WithTop ℝ}
    (hf : IsBisubmodular f) {p : V → ℝ} (hp : p ∈ bisubmodularPolyhedron f) :
    polyTangentCone (bisubmodularPolyhedron f) p =
      (PointedCone.hull ℝ
        (Pi.intCastAddMonoidHom V ''
          {α ∈ rootStepSet V | ∃ ε : ℝ, 0 < ε ∧
            p + ε • Pi.intCastAddMonoidHom V α ∈ bisubmodularPolyhedron f}) : Set (V → ℝ)) := by
  classical
  let R_act : Set (V → ℤ) := {α ∈ rootStepSet V |
    ∃ ε : ℝ, 0 < ε ∧ p + ε • Pi.intCastAddMonoidHom V α ∈ bisubmodularPolyhedron f}
  let K : PointedCone ℝ (V → ℝ) := PointedCone.hull ℝ (Pi.intCastAddMonoidHom V '' R_act)
  have hR_iff : ∀ α : V → ℤ, α ∈ R_act ↔ α ∈ rootStepSet V ∧
      ∀ x ∈ activeSignSet f p, Pi.intCastAddMonoidHom V α ⬝ᵥ signVecReal x ≤ 0 := fun α ↦
    and_congr_right fun _ ↦ exists_pos_smul_mem_bisubmodularPolyhedron_iff hp
  apply Set.Subset.antisymm
  · intro d hd
    change d ∈ K
    by_contra hd_not
    have hK_fg : K.FG := Submodule.fg_span
      ((finite_rootStepSet.subset fun _ (h : _ ∈ R_act) ↦ h.1).image (Pi.intCastAddMonoidHom V))
    obtain ⟨φ, hφ_nonneg, hφ_neg⟩ := hK_fg.exists_cone_dual_nonneg_and_lt_zero hd_not
    let w : V → ℝ := fun u ↦ -φ (Pi.single u 1)
    have hdot_phi : ∀ v : V → ℝ, v ⬝ᵥ w = -φ v := fun v ↦ by
      have hv_sum : v = ∑ u : V, v u • Pi.single u (1 : ℝ) := by
        ext u; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv_sum, map_sum]
      simp only [w, dotProduct, map_smul, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
    have hw_dual : ∀ α ∈ rootStepSet V,
        (∀ x ∈ activeSignSet f p, Pi.intCastAddMonoidHom V α ⬝ᵥ signVecReal x ≤ 0) →
        w ⬝ᵥ Pi.intCastAddMonoidHom V α ≤ 0 := fun α hα hact ↦ by
      have hα_K : Pi.intCastAddMonoidHom V α ∈ K :=
        PointedCone.subset_hull ⟨α, (hR_iff α).mpr ⟨hα, hact⟩, rfl⟩
      rw [dotProduct_comm, hdot_phi]
      exact neg_nonpos.mpr (hφ_nonneg _ hα_K)
    have hw_cone := w_mem_cone_activeSignSet hf hp w hw_dual
    have hd_polar : ∀ x ∈ activeSignSet f p, d ⬝ᵥ signVecReal x ≤ 0 := by
      rw [polyTangentCone_bisubmodularPolyhedron_eq_polarActive hp] at hd
      exact hd
    have hdw_le : d ⬝ᵥ w ≤ 0 := by
      refine Submodule.span_induction ?_ (by simp) ?_ ?_ hw_cone
      · rintro _ ⟨x, hx, rfl⟩; exact hd_polar x hx
      · intro a b _ _ ha hb; rw [dotProduct_add]; exact add_nonpos ha hb
      · rintro t a _ ha
        rw [dotProduct_smul]
        change (t : ℝ) * (d ⬝ᵥ a) ≤ 0
        exact mul_nonpos_of_nonneg_of_nonpos t.2 ha
    rw [hdot_phi] at hdw_le
    linarith
  · intro d hd
    have hsub : Pi.intCastAddMonoidHom V '' R_act ⊆
        polyTangentCone (bisubmodularPolyhedron f) p := by
      rintro _ ⟨α, hα, rfl⟩
      exact (mem_polyTangentCone_iff_exists_pos_smul
        (convex_bisubmodularPolyhedron f) hp).mpr hα.2
    exact (Submodule.span_le.mpr hsub) hd

end TangentCone

end Papers.arxiv_2303_06320
