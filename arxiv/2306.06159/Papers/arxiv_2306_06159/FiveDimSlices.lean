module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Berglund, Yang-Hui He, Elli Heyes,
   Edward Hirst, Vishnu Jejjala, Andre Lukas, "New Calabi-Yau Manifolds from Genetic
   Algorithms", arXiv:2306.06159 (v2), https://arxiv.org/abs/2306.06159, DOI:
   https://doi.org/10.1016/j.physletb.2024.138504. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06159.FiveDimCerts

import Mathlib.Data.Int.Interval

/-!
# Five-Dimensional Coordinate Slices and Master Certificates for `arXiv:2306.06159v2`

Computable reflexivity/polarity master certificates, coordinatewise box-bound checkers,
five-dimensional lattice box slicing, facet relative-interior predicates, and slice-counting
theorems for Appendix D of Berglund--He--Heyes--Hirst--Jejjala--Lukas (`arXiv:2306.06159v2`)
under standard Lean axioms.

## Main declarations

* `checkCertsT`, `MasterProp`, `master_of_checkT`, `checkCoordBounds`, `coordBounds5_of_check`.
* `intRange`, `mem_intRange`, `nodup_intRange`, `box5`, `mem_box5`, `nodup_box5`,
  `nodup_box5_map`, `disjoint_of_proj`, `div_mod_three`.
* `IsFacetIntLat`, `isFacetIntLat_def`, `isValidT`, `isOneNeg1`, `isFacetIntT`, `sliceStats`,
  `isValidT_iff`, `lattice_counts_of_sliceStats`, `latticePointCount_dual_eq_ncard`,
  `latticePointCount_primal_eq_ncard`, `dualPolar_lattice_mem_iff_of_check`.
-/

public section

namespace Papers.arxiv_2306_06159

open Set Toric.BatyrevHodge Toric.Examples
open TauCeti.Toric hiding isIntegralLattice_stdIncl latticePointCount latticePointCount_def stdIncl
open scoped Pointwise

/-! ### 1. Master Reflexivity and Polarity Certificate -/

/-- Computable 5D reflexivity, polarity, and extreme-point certificate checker. -/
@[expose] def checkCertsT (vs qs : List T5) (cs : List ℤ) (as : List (List ℤ)) (K : ℤ)
    (candsC : List T5) (candsI : List (ℕ × ℤ × T5)) (combsQ combsV : List I5) : Bool :=
  decide (0 < vs.length) && decide (0 < K) &&
  (cs.length == vs.length) && cs.all (0 < ·) && (linCombT cs vs == (0, 0, 0, 0, 0)) &&
  (as.length == 5) && (List.range 5).all (fun k ↦
    let ak := as[k]!
    (ak.length == vs.length) && (ak.sum == 0) && (linCombT ak vs == basisT5 k K)) &&
  vs.all (fun v ↦ qs.all fun q ↦ decide (-1 ≤ dot5T v q)) &&
  candsI.all (fun x ↦ decide (x.1 < vs.length)) &&
  (sub5 vs).all (fun (u0, u1, u2, u3, u4) ↦
    qs.any (fun q ↦ decide (dot5T u0 q = -1) && decide (dot5T u1 q = -1) &&
      decide (dot5T u2 q = -1) && decide (dot5T u3 q = -1) && decide (dot5T u4 q = -1)) ||
    candsC.any (fun cv ↦ (cv != (0, 0, 0, 0, 0)) &&
      (linComb5T cv u0 u1 u2 u3 u4 == (0, 0, 0, 0, 0))) ||
    candsI.any (fun (ai, d, lam) ↦ decide (0 < d) &&
      decide (d < lam.1 + lam.2.1 + lam.2.2.1 + lam.2.2.2.1 + lam.2.2.2.2) &&
      (linComb5T lam u0 u1 u2 u3 u4 == smulT d vs[ai]!))) &&
  (combsQ.length == qs.length) &&
  (List.zip qs combsQ).all (fun (q, (i0, i1, i2, i3, i4)) ↦
    decide (i0 < vs.length) && decide (i1 < vs.length) && decide (i2 < vs.length) &&
    decide (i3 < vs.length) && decide (i4 < vs.length) &&
    let v0 := vs[i0]!; let v1 := vs[i1]!; let v2 := vs[i2]!
    let v3 := vs[i3]!; let v4 := vs[i4]!
    decide (dot5T v0 q = -1) && decide (dot5T v1 q = -1) && decide (dot5T v2 q = -1) &&
    decide (dot5T v3 q = -1) && decide (dot5T v4 q = -1) && (d5T v0 v1 v2 v3 v4 != 0)) &&
  (combsV.length == vs.length) &&
  (List.zip vs combsV).all (fun (v, (i0, i1, i2, i3, i4)) ↦
    decide (i0 < qs.length) && decide (i1 < qs.length) && decide (i2 < qs.length) &&
    decide (i3 < qs.length) && decide (i4 < qs.length) &&
    let q0 := qs[i0]!; let q1 := qs[i1]!; let q2 := qs[i2]!
    let q3 := qs[i3]!; let q4 := qs[i4]!
    decide (dot5T v q0 = -1) && decide (dot5T v q1 = -1) && decide (dot5T v q2 = -1) &&
    decide (dot5T v q3 = -1) && decide (dot5T v q4 = -1) && (d5T q0 q1 q2 q3 q4 != 0)) &&
  listNodup vs && listNodup qs

private theorem colsT_length {p : ℕ} (A : Matrix (Fin 5) (Fin p) ℤ) : (colsT A).length = p := by
  change ((List.finRange p).map fun a ↦ (A 0 a, A 1 a, A 2 a, A 3 a, A 4 a)).length = p; simp

private theorem colsT_getElem {p : ℕ} (A : Matrix (Fin 5) (Fin p) ℤ) (i : Fin p) :
    (colsT A)[i.1]'(by rw [colsT_length]; exact i.2) = toT5 (col5 A i) := by
  change ((List.finRange p).map fun a ↦ (A 0 a, A 1 a, A 2 a, A 3 a, A 4 a))[i.1]'(by simp) = _
  simp only [List.getElem_map, List.getElem_finRange]; rfl

private theorem inj_of_colsT_nodup {p : ℕ} {X : Matrix (Fin 5) (Fin p) ℤ}
    (hnd : listNodup (colsT X) = true) : Function.Injective (columnVec X) := by
  have hn := nodup_of_listNodup hnd
  change ((List.finRange p).map fun a ↦ (X 0 a, X 1 a, X 2 a, X 3 a, X 4 a)).Nodup at hn
  have hi := (List.nodup_map_iff_inj_on (List.nodup_finRange p)).mp hn
  have hfun (i₁ i₂ : Fin p) (h : columnVec X i₁ = columnVec X i₂) :
      (fun j : Fin 5 ↦ X j i₁) = (fun j ↦ X j i₂) :=
    funext fun j ↦ by simpa only [columnVec_apply] using congrFun h j
  exact fun i₁ i₂ h ↦ hi i₁ (List.mem_finRange i₁) i₂ (List.mem_finRange i₂)
    (congrArg toT5 (hfun i₁ i₂ h))

private theorem activeDet5_of_zip {p q : ℕ} {A : Matrix (Fin 5) (Fin p) ℤ}
    {B : Matrix (Fin 5) (Fin q) ℤ} {as bs : List T5} {combs : List I5}
    (has : colsT A = as) (hbs : colsT B = bs) (hlen : combs.length = bs.length)
    (hcert : ∀ x ∈ List.zip bs combs,
      ((((x.2.1 < as.length ∧ x.2.2.1 < as.length) ∧ x.2.2.2.1 < as.length) ∧
          x.2.2.2.2.1 < as.length) ∧ x.2.2.2.2.2 < as.length) ∧
        ((((dot5T as[x.2.1]! x.1 = -1 ∧ dot5T as[x.2.2.1]! x.1 = -1) ∧
            dot5T as[x.2.2.2.1]! x.1 = -1) ∧ dot5T as[x.2.2.2.2.1]! x.1 = -1) ∧
          dot5T as[x.2.2.2.2.2]! x.1 = -1) ∧
        d5T as[x.2.1]! as[x.2.2.1]! as[x.2.2.2.1]! as[x.2.2.2.2.1]! as[x.2.2.2.2.2]! ≠ 0) :
    ∀ b : Fin q, ∃ comb : Fin 5 → Fin p,
      (∀ k : Fin 5, dot5 (col5 A (comb k)) (col5 B b) = -1) ∧
      (Matrix.of fun k j ↦ A j (comb k)).det ≠ 0 := fun b ↦ by
  subst has hbs
  have hlenA : (colsT A).length = p := colsT_length A
  have hlenB : (colsT B).length = q := colsT_length B
  have hm_zip : ((colsT B)[b.1]'(hlenB.symm ▸ b.2), combs[b.1]'(by omega)) ∈
      List.zip (colsT B) combs :=
    List.mem_iff_getElem.mpr ⟨b.1, by simp [hlenB, hlen], by simp⟩
  have hc := hcert _ hm_zip
  rcases hcb : combs[b.1]'(by omega) with ⟨i0, i1, i2, i3, i4⟩; rw [hcb] at hc; dsimp only at hc
  obtain ⟨⟨⟨⟨⟨hi0, hi1⟩, hi2⟩, hi3⟩, hi4⟩, ⟨⟨⟨⟨hd0, hd1⟩, hd2⟩, hd3⟩, hd4⟩, hdet⟩ := hc
  let comb : Fin 5 → Fin p := ![⟨i0, hlenA ▸ hi0⟩, ⟨i1, hlenA ▸ hi1⟩,
    ⟨i2, hlenA ▸ hi2⟩, ⟨i3, hlenA ▸ hi3⟩, ⟨i4, hlenA ▸ hi4⟩]
  simp only [getElem!_pos (colsT A) i0 hi0, getElem!_pos (colsT A) i1 hi1,
    getElem!_pos (colsT A) i2 hi2, getElem!_pos (colsT A) i3 hi3,
    getElem!_pos (colsT A) i4 hi4, colsT_getElem A ⟨i0, hlenA ▸ hi0⟩,
    colsT_getElem A ⟨i1, hlenA ▸ hi1⟩, colsT_getElem A ⟨i2, hlenA ▸ hi2⟩,
    colsT_getElem A ⟨i3, hlenA ▸ hi3⟩, colsT_getElem A ⟨i4, hlenA ▸ hi4⟩,
    colsT_getElem B b] at hd0 hd1 hd2 hd3 hd4 hdet
  exact ⟨comb, fun k ↦ by fin_cases k <;> assumption,
    by rw [← d5T_eq_det (Matrix.of fun k j ↦ A j (comb k))]; exact hdet⟩

/-- Bundled reflexivity, dual-polytope, extreme-point, and active-facet properties for a
primal/dual matrix pair `(V, Q)`. -/
abbrev MasterProp {m r : ℕ}
    (V : Matrix (Fin 5) (Fin m) ℤ) (Q : Matrix (Fin 5) (Fin r) ℤ) : Prop :=
  IsReflexivePolytope (isIntegralLattice_stdIncl 5) (polytopeOfMatrix V) ∧
    dualPolar (polytopeOfMatrix V) = primalPolytopeOfMatrix Q ∧
    (dualPolar (polytopeOfMatrix V)).extremePoints ℝ =
      stdIncl 5 '' (columnFinset Q : Set (Fin 5 → ℤ)) ∧
    IsVertexMatrix V ∧
    (polytopeOfMatrix V).extremePoints ℝ =
      dualCharacter (isIntegralLattice_stdIncl 5) ''
        (stdDotChar '' (columnFinset V : Set (Fin 5 → ℤ))) ∧
    Function.Injective (columnVec V) ∧ Function.Injective (columnVec Q) ∧
    (∀ i : Fin m, ∃ comb : Fin 5 → Fin r,
      (∀ k : Fin 5, ∑ j : Fin 5, Q j (comb k) * columnVec V i j = -1) ∧
      (Matrix.of fun k j ↦ Q j (comb k)).det ≠ 0) ∧
    (∀ b : Fin r, ∃ comb : Fin 5 → Fin m,
      (∀ k : Fin 5, ∑ j : Fin 5, V j (comb k) * columnVec Q b j = -1) ∧
      (Matrix.of fun k j ↦ V j (comb k)).det ≠ 0) ∧
    (∀ a : Fin m, ∀ b : Fin r, -1 ≤ dot5 (col5 V a) (col5 Q b))

/-- Derives `MasterProp V Q` from a verified `checkCertsT` certificate. -/
theorem master_of_checkT {m r : ℕ}
    {V : Matrix (Fin 5) (Fin m) ℤ} {Q : Matrix (Fin 5) (Fin r) ℤ}
    {vs qs : List T5} (hvs : colsT V = vs) (hqs : colsT Q = qs)
    {cs : List ℤ} {as : List (List ℤ)} {K : ℤ}
    {candsC : List T5} {candsI : List (ℕ × ℤ × T5)} {combsQ combsV : List I5}
    (hcheck : checkCertsT vs qs cs as K candsC candsI combsQ combsV = true) :
    MasterProp V Q := by
  subst hvs hqs
  have hvs_len : (colsT V).length = m := colsT_length V
  have hqs_len : (colsT Q).length = r := colsT_length Q
  simp only [checkCertsT, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
    List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hK⟩, hcs_len⟩, hcs_pos⟩, hcs_sum⟩, has_len⟩, has_cert⟩,
    hpair⟩, hcandsI⟩, hverts⟩, hQ_len⟩, hQ_cert⟩, hV_len⟩, hV_cert⟩, hndV⟩, hndQ⟩ := hcheck
  let c : Fin m → ℤ := fun i ↦ cs[i.1]'(by omega)
  have hc_pos : ∀ i : Fin m, 0 < c i := fun i ↦ hcs_pos _ (List.getElem_mem _)
  have hc_sum : ∑ i : Fin m, c i • columnVec V i = 0 := by
    have h1 := linCombT_eq_sum cs (by omega : cs.length = m) (col5 V)
    change linCombT cs (colsT V) = _ at h1
    rw [h1, show (0, 0, 0, 0, 0) = toT5 0 from rfl] at hcs_sum
    simpa only [col5_eq_columnVec] using toT5_injective hcs_sum
  have has_k_len (k : Fin 5) : (as[k.1]'(by omega)).length = m := by
    have hk := has_cert k.1 (List.mem_range.mpr k.2)
    rw [getElem!_pos as k.1 (by omega)] at hk; omega
  let a : Fin 5 → Fin m → ℤ := fun k i ↦
    (as[k.1]'(by omega))[i.1]'(by have := has_k_len k; omega)
  have ha_sum0 : ∀ k : Fin 5, ∑ i : Fin m, a k i = 0 := fun k ↦ by
    have hk := has_cert k.1 (List.mem_range.mpr k.2); rw [getElem!_pos as k.1 (by omega)] at hk
    have hlist : as[k.1]'(by omega) = (List.finRange m).map (a k) :=
      List.ext_getElem (by simp [has_k_len k]) fun _ _ _ ↦ by simp [a]
    rw [← hk.1.2, hlist, Fin.sum_univ_def]
  have ha_basis : ∀ k : Fin 5,
      ∑ i : Fin m, a k i • columnVec V i = K • fun j ↦ if j = k then 1 else 0 := fun k ↦ by
    have hk := has_cert k.1 (List.mem_range.mpr k.2); rw [getElem!_pos as k.1 (by omega)] at hk
    have h1 := linCombT_eq_sum (as[k.1]'(by omega)) (has_k_len k) (col5 V)
    change linCombT (as[k.1]'(by omega)) (colsT V) = _ at h1; rw [hk.2] at h1
    have hb : basisT5 k.1 K = toT5 (K • fun j : Fin 5 ↦ if j = k then 1 else 0) := by
      have hsmul : (K • fun j : Fin 5 ↦ if j = k then (1 : ℤ) else 0) =
          fun j ↦ if j = k then K else 0 := by ext j; simp
      rw [hsmul]; fin_cases k <;> rfl
    rw [hb] at h1; simpa only [col5_eq_columnVec] using toT5_injective h1.symm
  have h0V := zero_mem_interior_primalPolytope_of_cert (hvs_len ▸ hm) V c hc_pos hc_sum a K hK
    ha_sum0 ha_basis
  have hpair' : ∀ i : Fin m, ∀ b : Fin r, -1 ≤ dot5 (col5 V i) (col5 Q b) := fun i b ↦ by
    have h := hpair ((colsT V)[i.1]'(hvs_len.symm ▸ i.2)) (List.getElem_mem _)
      ((colsT Q)[b.1]'(hqs_len.symm ▸ b.2)) (List.getElem_mem _)
    rwa [colsT_getElem V i, colsT_getElem Q b] at h
  have hverts' : ∀ g : Fin 5 → Fin m, StrictMono g →
      (∃ b : Fin r, ∀ k : Fin 5, dot5 (col5 V (g k)) (col5 Q b) = -1) ∨
      (∃ cv : Fin 5 → ℤ, cv ≠ 0 ∧ ∑ k : Fin 5, cv k • col5 V (g k) = 0) ∨
      (∃ (ai : Fin m) (d : ℤ) (lam : Fin 5 → ℤ), 0 < d ∧ d < ∑ k : Fin 5, lam k ∧
        (∑ k : Fin 5, lam k • col5 V (g k)) = d • col5 V ai) := fun g hg ↦ by
    have hmem5 := mem_sub5 (l := colsT V) (i := (g 0).1) (j := (g 1).1) (k := (g 2).1)
      (p := (g 3).1) (q := (g 4).1) (hg (by decide : (0 : Fin 5) < 1))
      (hg (by decide : (1 : Fin 5) < 2)) (hg (by decide : (2 : Fin 5) < 3))
      (hg (by decide : (3 : Fin 5) < 4)) (hvs_len.symm ▸ (g 4).2)
    rw [colsT_getElem V (g 0), colsT_getElem V (g 1), colsT_getElem V (g 2),
      colsT_getElem V (g 3), colsT_getElem V (g 4)] at hmem5
    rcases hverts _ hmem5 with (⟨q, hq_mem, hq⟩ | ⟨cv, _, hcv_ne, hcv_sum⟩) |
      ⟨⟨ai, d, lam⟩, hI_mem, ⟨hd, hlt⟩, hlam⟩
    · obtain ⟨b, hb_lt, hb_eq⟩ := List.mem_iff_getElem.mp hq_mem
      have hb_eq' : toT5 (col5 Q ⟨b, hqs_len ▸ hb_lt⟩) = q := by
        rw [← colsT_getElem Q ⟨b, _⟩, hb_eq]
      refine Or.inl ⟨⟨b, hqs_len ▸ hb_lt⟩, fun k ↦ ?_⟩
      rw [← hb_eq'] at hq; fin_cases k <;> tauto
    · refine Or.inr (Or.inl ⟨ofT5 cv, fun h ↦ hcv_ne (by rw [← toT5_ofT5 cv, h]; rfl), ?_⟩)
      exact toT5_injective (by rw [Fin.sum_univ_five, ← linComb5T_eq, toT5_ofT5, hcv_sum]; rfl)
    · have hai : ai < m := hvs_len ▸ hcandsI (ai, d, lam) hI_mem
      refine Or.inr (Or.inr ⟨⟨ai, hai⟩, d, ofT5 lam, hd,
        by rw [Fin.sum_univ_five]; exact hlt, toT5_injective ?_⟩)
      rw [Fin.sum_univ_five, ← linComb5T_eq, toT5_ofT5, hlam,
        getElem!_pos (colsT V) ai (hvs_len.symm ▸ hai), colsT_getElem V ⟨ai, hai⟩]; rfl
  obtain ⟨hΔ, hpol, hextQ_sub⟩ := reflexivity_of_certs V Q h0V hpair' hverts'
  have hQ_res := activeDet5_of_zip rfl rfl hQ_len hQ_cert
  have hV_res := activeDet5_of_zip rfl rfl hV_len fun x hx ↦ by
    have h := hV_cert x hx
    rwa [dot5T_comm x.1, dot5T_comm x.1, dot5T_comm x.1, dot5T_comm x.1, dot5T_comm x.1] at h
  have hextQ : (dualPolar (polytopeOfMatrix V)).extremePoints ℝ =
      stdIncl 5 '' (columnFinset Q : Set (Fin 5 → ℤ)) := by
    refine Subset.antisymm hextQ_sub ?_; rintro _ ⟨v, hv, rfl⟩
    obtain ⟨b, rfl⟩ := mem_columnFinset.mp (Finset.mem_coe.mp hv)
    obtain ⟨comb, hact, hdet⟩ := hQ_res b
    rw [← col5_eq_columnVec, dualPolar_polytopeOfMatrix_eq_polyhedron]
    exact extremePoint_of_active_det5 V (col5 Q b) (fun i ↦ hpair' i b) comb hact hdet
  have hV_ext_pt : ∀ i : Fin m,
      dualCharacter (isIntegralLattice_stdIncl 5) (stdDotChar (columnVec V i)) ∈
        (polytopeOfMatrix V).extremePoints ℝ := fun i ↦ by
    obtain ⟨comb, hact, hdet⟩ := hV_res i
    have hext := extremePoint_of_active_det5 Q (col5 V i)
      (fun b ↦ by have h := hpair' i b; rw [dot5_eq_sum] at h ⊢; simpa [mul_comm] using h)
      comb hact hdet
    rw [col5_eq_columnVec] at hext
    rw [← stdDotEquiv_stdIncl, polytopeOfMatrix_eq_image_polyhedron hΔ hpol]
    refine ⟨⟨_, hext.1, rfl⟩, fun _ ⟨_, hy₁, hx₁⟩ _ ⟨_, hy₂, hx₂⟩ ⟨s, t, hs, ht, hst, hseg⟩ ↦ ?_⟩
    subst hx₁; subst hx₂
    exact congrArg (stdDotEquiv 5) (hext.2 hy₁ hy₂ ⟨s, t, hs, ht, hst,
      (stdDotEquiv 5).injective (by simpa [map_add, map_smul] using hseg)⟩)
  have hextV : (polytopeOfMatrix V).extremePoints ℝ =
      dualCharacter (isIntegralLattice_stdIncl 5) ''
        (stdDotChar '' (columnFinset V : Set (Fin 5 → ℤ))) := by
    refine Subset.antisymm (fun x hx ↦ ?_) ?_
    · rw [polytopeOfMatrix_eq_convexHull] at hx
      obtain ⟨v, hv, rfl⟩ := extremePoints_convexHull_subset hx
      exact ⟨stdDotChar v, ⟨v, hv, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      obtain ⟨i, rfl⟩ := mem_columnFinset.mp (Finset.mem_coe.mp hv); exact hV_ext_pt i
  have hinjV := inj_of_colsT_nodup hndV
  refine ⟨hΔ, hpol, hextQ, (isVertexMatrix_def V).mpr ⟨hinjV, hV_ext_pt⟩,
    hextV, hinjV, inj_of_colsT_nodup hndQ, fun i ↦ ?_, fun b ↦ ?_, hpair'⟩
  · obtain ⟨comb, hact, hdet⟩ := hV_res i
    exact ⟨comb, fun k ↦ by simpa [dot5_eq_sum, col5_eq_columnVec] using hact k, hdet⟩
  · obtain ⟨comb, hact, hdet⟩ := hQ_res b
    exact ⟨comb, fun k ↦ by simpa [dot5_eq_sum, col5_eq_columnVec] using hact k, hdet⟩

/-! ### 2. Coordinate Bounds, Slicing Boxes, and Facet-Interior Counts -/

/-- Computable certificate checker for coordinatewise box bounds on lattice points satisfying
`-1 ≤ dot5 (col5 F b) z`. -/
@[expose] def checkCoordBounds {r : ℕ} (F : Matrix (Fin 5) (Fin r) ℤ)
    (lo hi : Fin 5 → ℤ) (w_lo w_hi : Fin 5 → Fin r → ℕ) (D_lo D_hi : Fin 5 → ℤ) : Bool :=
  (List.finRange 5).all fun j ↦
    decide (0 < D_lo j) && decide (0 < D_hi j) &&
    (toT5 (fun k ↦ ((List.finRange r).map fun b ↦ (w_lo j b : ℤ) * F k b).sum) ==
      toT5 (fun k ↦ if k = j then D_lo j else 0)) &&
    (toT5 (fun k ↦ ((List.finRange r).map fun b ↦ (w_hi j b : ℤ) * F k b).sum) ==
      toT5 (fun k ↦ if k = j then -D_hi j else 0)) &&
    decide (((List.finRange r).map fun b ↦ (w_lo j b : ℤ)).sum ≤ -D_lo j * lo j) &&
    decide (((List.finRange r).map fun b ↦ (w_hi j b : ℤ)).sum ≤ D_hi j * hi j)

/-- Extracts coordinate intervals for `z` from a verified `checkCoordBounds` certificate. -/
theorem coordBounds5_of_check {r : ℕ} {F : Matrix (Fin 5) (Fin r) ℤ}
    {l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : ℤ} {w_lo w_hi : Fin 5 → Fin r → ℕ} {D_lo D_hi : Fin 5 → ℤ}
    (hc : checkCoordBounds F ![l0, l1, l2, l3, l4] ![h0, h1, h2, h3, h4]
      w_lo w_hi D_lo D_hi = true)
    {z : Fin 5 → ℤ} (hz : ∀ b : Fin r, -1 ≤ dot5 (col5 F b) z) :
    (l0 ≤ z 0 ∧ z 0 ≤ h0) ∧ (l1 ≤ z 1 ∧ z 1 ≤ h1) ∧ (l2 ≤ z 2 ∧ z 2 ≤ h2) ∧
      (l3 ≤ z 3 ∧ z 3 ≤ h3) ∧ (l4 ≤ z 4 ∧ z 4 ≤ h4) := by
  simp only [checkCoordBounds, List.all_eq_true, List.mem_finRange, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, true_implies] at hc
  have hdot (j : Fin 5) (w : Fin r → ℕ) (D : ℤ)
      (hlin : (fun k : Fin 5 ↦ ∑ b : Fin r, (w b : ℤ) * F k b) =
        (fun k : Fin 5 ↦ if k = j then D else 0)) :
      -(∑ b : Fin r, (w b : ℤ)) ≤ D * z j := by
    have heq : D * z j = ∑ b : Fin r, (w b : ℤ) * dot5 (col5 F b) z := by
      rw [show D * z j = ∑ k : Fin 5, (if k = j then D else 0) * z k from by
        rw [Finset.sum_eq_single j (fun _ _ hkj ↦ by simp [hkj])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp,
        show (∑ k : Fin 5, (if k = j then D else 0) * z k) =
          ∑ k : Fin 5, (∑ b : Fin r, (w b : ℤ) * F k b) * z k from
          Finset.sum_congr rfl fun k _ ↦ by rw [← congrFun hlin k]]
      simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [dot5_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [col5_eq_columnVec, columnVec_apply]
    rw [heq, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun b _ ↦ by
      have := hz b; have : (0 : ℤ) ≤ (w b : ℤ) := Int.natCast_nonneg _; nlinarith
  have hAll (j : Fin 5) : ![l0, l1, l2, l3, l4] j ≤ z j ∧ z j ≤ ![h0, h1, h2, h3, h4] j := by
    obtain ⟨⟨⟨⟨⟨hd1, hd2⟩, hlo⟩, hhi⟩, hsl⟩, hsh⟩ := hc j
    simp_rw [← Fin.sum_univ_def] at hsl hsh
    have h1 := hdot j (w_lo j) (D_lo j) (by simpa [Fin.sum_univ_def] using toT5_injective hlo)
    have h2 := hdot j (w_hi j) (-D_hi j) (by simpa [Fin.sum_univ_def] using toT5_injective hhi)
    exact ⟨by nlinarith, by nlinarith⟩
  exact ⟨by simpa using hAll 0, by simpa using hAll 1, by simpa using hAll 2,
    by simpa using hAll 3, by simpa using hAll 4⟩

/-- Computable integer interval `[lo, hi]` as a list. -/
@[expose] def intRange (lo hi : ℤ) : List ℤ :=
  (List.range (hi + 1 - lo).toNat).map fun n : ℕ ↦ lo + (n : ℤ)
/-- Membership characterization for `intRange lo hi`. -/
theorem mem_intRange {lo hi x : ℤ} : x ∈ intRange lo hi ↔ lo ≤ x ∧ x ≤ hi := by
  simp only [intRange, List.mem_map, List.mem_range, Int.lt_toNat]
  exact ⟨fun ⟨n, _, _⟩ ↦ ⟨by linarith [Int.natCast_nonneg n], by linarith⟩,
    fun ⟨_, _⟩ ↦ ⟨(x - lo).toNat, by omega, by omega⟩⟩
/-- Every `intRange lo hi` list has no duplicate elements. -/
theorem nodup_intRange (lo hi : ℤ) : (intRange lo hi).Nodup :=
  List.Nodup.map (fun _ _ h ↦ by omega) List.nodup_range

/-- Computable five-dimensional dependent lattice box enumeration as `T5` tuples. -/
@[expose] def box5 (s0 : List ℤ) (s1 : ℤ → List ℤ) (s2 : ℤ → ℤ → List ℤ)
    (s3 : ℤ → ℤ → ℤ → List ℤ) (s4 : ℤ → ℤ → ℤ → ℤ → List ℤ) : List T5 :=
  s0.flatMap fun a ↦ (s1 a).flatMap fun b ↦ (s2 a b).flatMap fun c ↦
    (s3 a b c).flatMap fun d ↦ (s4 a b c d).map fun e ↦ (a, b, c, d, e)

/-- Membership characterization for `box5`. -/
theorem mem_box5 {s0 : List ℤ} {s1 : ℤ → List ℤ} {s2 : ℤ → ℤ → List ℤ}
    {s3 : ℤ → ℤ → ℤ → List ℤ} {s4 : ℤ → ℤ → ℤ → ℤ → List ℤ} {t : T5} :
    t ∈ box5 s0 s1 s2 s3 s4 ↔
      t.1 ∈ s0 ∧ t.2.1 ∈ s1 t.1 ∧ t.2.2.1 ∈ s2 t.1 t.2.1 ∧
        t.2.2.2.1 ∈ s3 t.1 t.2.1 t.2.2.1 ∧ t.2.2.2.2 ∈ s4 t.1 t.2.1 t.2.2.1 t.2.2.2.1 := by
  rcases t with ⟨a, b, c, d, e⟩; simp only [box5, List.mem_flatMap, List.mem_map]; constructor
  · rintro ⟨_, ha', _, hb', _, hc', _, hd', _, he', h⟩; cases h; exact ⟨ha', hb', hc', hd', he'⟩
  · rintro ⟨ha, hb, hc, hd, he⟩; exact ⟨a, ha, b, hb, c, hc, d, hd, e, he, rfl⟩

private theorem nodup_flatMap_of_proj {α β : Type*} (proj : β → α) {l : List α}
    {f : α → List β} (hl : l.Nodup) (hf : ∀ x, (f x).Nodup)
    (hp : ∀ x y, y ∈ f x → proj y = x) : (l.flatMap f).Nodup :=
  List.nodup_flatMap.mpr ⟨fun x _ ↦ hf x,
    hl.imp fun hne y hy1 hy2 ↦ hne ((hp _ y hy1).symm.trans (hp _ y hy2))⟩

/-- `box5` has no duplicate elements whenever every fiber list is duplicate-free. -/
theorem nodup_box5 {s0 : List ℤ} {s1 : ℤ → List ℤ} {s2 : ℤ → ℤ → List ℤ}
    {s3 : ℤ → ℤ → ℤ → List ℤ} {s4 : ℤ → ℤ → ℤ → ℤ → List ℤ}
    (h0 : s0.Nodup) (h1 : ∀ a, (s1 a).Nodup) (h2 : ∀ a b, (s2 a b).Nodup)
    (h3 : ∀ a b c, (s3 a b c).Nodup) (h4 : ∀ a b c d, (s4 a b c d).Nodup) :
    (box5 s0 s1 s2 s3 s4).Nodup :=
  nodup_flatMap_of_proj (·.1) h0 (fun a ↦ nodup_flatMap_of_proj (·.2.1) (h1 a) (fun b ↦
    nodup_flatMap_of_proj (·.2.2.1) (h2 a b) (fun c ↦ nodup_flatMap_of_proj (·.2.2.2.1) (h3 a b c)
      (fun d ↦ (h4 a b c d).map fun _ _ h ↦ by cases h; rfl)
      (fun _ _ ht ↦ by simp only [List.mem_map] at ht; rcases ht with ⟨_, _, rfl⟩; rfl))
      (fun _ _ ht ↦ by
        simp only [List.mem_flatMap, List.mem_map] at ht; rcases ht with ⟨_, _, _, _, rfl⟩; rfl))
    (fun _ _ ht ↦ by
      simp only [List.mem_flatMap, List.mem_map] at ht
      rcases ht with ⟨_, _, _, _, _, _, rfl⟩; rfl))
    (fun _ _ ht ↦ by
      simp only [List.mem_flatMap, List.mem_map] at ht
      rcases ht with ⟨_, _, _, _, _, _, _, _, rfl⟩; rfl)

/-- Injectively permuted `box5` enumerations remain duplicate-free. -/
theorem nodup_box5_map {perm : T5 → T5} (hperm : Function.Injective perm)
    {s0 : List ℤ} {s1 : ℤ → List ℤ} {s2 : ℤ → ℤ → List ℤ}
    {s3 : ℤ → ℤ → ℤ → List ℤ} {s4 : ℤ → ℤ → ℤ → ℤ → List ℤ}
    (h0 : s0.Nodup) (h1 : ∀ a, (s1 a).Nodup) (h2 : ∀ a b, (s2 a b).Nodup)
    (h3 : ∀ a b c, (s3 a b c).Nodup) (h4 : ∀ a b c d, (s4 a b c d).Nodup) :
    ((box5 s0 s1 s2 s3 s4).map perm).Nodup := (nodup_box5 h0 h1 h2 h3 h4).map hperm

/-- Slices with distinct constant projections along an injective map are pairwise disjoint. -/
theorem disjoint_of_proj {K : ℕ} {α : Type*} (slices : Fin K → List T5)
    (proj : T5 → α) (c : Fin K → α) (hc : Function.Injective c)
    (hp : ∀ k t, t ∈ slices k → proj t = c k) :
    Pairwise fun k₁ k₂ ↦ List.Disjoint (slices k₁) (slices k₂) :=
  fun _ _ hne t h1 h2 ↦ hne (hc ((hp _ t h1).symm.trans (hp _ t h2)))

/-- Quotient/remainder identities `(q * 3 + r) / 3 = q` and `(q * 3 + r) % 3 = r` for `r < 3`. -/
theorem div_mod_three {q r : ℕ} (hr : r < 3) :
    (q * 3 + r) / 3 = q ∧ (q * 3 + r) % 3 = r := ⟨by omega, by omega⟩

/-- Facet relative-interior lattice point predicate on `Fin 5 → ℤ` for facet `a` of `F`. -/
def IsFacetIntLat {m : ℕ} (F : Matrix (Fin 5) (Fin m) ℤ) (a : Fin m) (z : Fin 5 → ℤ) : Prop :=
  (∑ j : Fin 5, F j a * z j = -1) ∧ ∀ a' : Fin m, a' ≠ a → 0 ≤ ∑ j : Fin 5, F j a' * z j
theorem isFacetIntLat_def {m : ℕ} (F : Matrix (Fin 5) (Fin m) ℤ) (a : Fin m) (z : Fin 5 → ℤ) :
    IsFacetIntLat F a z ↔
      (∑ j : Fin 5, F j a * z j = -1) ∧
        ∀ a' : Fin m, a' ≠ a → 0 ≤ ∑ j : Fin 5, F j a' * z j := by rfl

/-- Computable check that `t : T5` satisfies `-1 ≤ dot5T c t` for every `c` in `cols`. -/
@[expose] def isValidT (cols : List T5) (t : T5) : Bool :=
  cols.all fun c ↦ decide (-1 ≤ dot5T c t)
/-- Computable check that `t : T5` has dot product `-1` with exactly one `c` in `cols`. -/
@[expose] def isOneNeg1 (cols : List T5) (t : T5) : Bool :=
  (cols.map (dot5T · t)).count (-1) == 1
/-- Computable check that `t : T5` lies in the relative interior of one facet of `cols`. -/
@[expose] def isFacetIntT (cols : List T5) (t : T5) : Bool :=
  isOneNeg1 cols t && isValidT cols t
/-- Counts `(valid lattice points, facet-interior points)` in `pts` relative to `cols`. -/
@[expose] def sliceStats (cols pts : List T5) : ℕ × ℕ :=
  let v := pts.filter (isValidT cols); (v.length, (v.filter (isOneNeg1 cols)).length)
private theorem sliceStats_eq (cols pts : List T5) :
    sliceStats cols pts =
      ((pts.filter (isValidT cols)).length, (pts.filter (isFacetIntT cols)).length) := by
  rw [sliceStats, List.filter_filter]; rfl

/-- Equivalence between `isValidT (colsT F) (toT5 z) = true` and dual-cone bounds for `z`. -/
theorem isValidT_iff {m : ℕ} (F : Matrix (Fin 5) (Fin m) ℤ) (z : Fin 5 → ℤ) :
    isValidT (colsT F) (toT5 z) = true ↔ ∀ a : Fin m, -1 ≤ dot5 (col5 F a) z := by
  change ((List.finRange m).map fun a ↦ (F 0 a, F 1 a, F 2 a, F 3 a, F 4 a)).all
    (fun c ↦ decide (-1 ≤ dot5T c (toT5 z))) = true ↔ _
  simp only [List.all_eq_true, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, decide_eq_true_eq]
  exact forall_congr' fun _ ↦ Iff.rfl

private theorem count_map_eq_filter_len {α β : Type*} [BEq β] [LawfulBEq β]
    (l : List α) (f : α → β) (x : β) :
    (l.map f).count x = (l.filter (fun a ↦ f a == x)).length := by
  induction l with | nil => simp | cons a t ih =>
    simp only [List.map_cons, List.count_cons, List.filter_cons]
    by_cases h : f a = x <;> simp [h, ih]

private theorem isFacetIntT_iff {m : ℕ} (F : Matrix (Fin 5) (Fin m) ℤ) (z : Fin 5 → ℤ) :
    isFacetIntT (colsT F) (toT5 z) = true ↔ ∃ a : Fin m, IsFacetIntLat F a z := by
  simp only [isFacetIntT, isOneNeg1, Bool.and_eq_true, beq_iff_eq, isValidT_iff]
  have hmap : (colsT F).map (dot5T · (toT5 z)) =
      (List.finRange m).map (fun a ↦ dot5 (col5 F a) z) := by
    change ((List.finRange m).map fun a ↦ (F 0 a, F 1 a, F 2 a, F 3 a, F 4 a)).map _ = _
    simp only [List.map_map]; rfl
  rw [hmap, count_map_eq_filter_len]
  set xs := (List.finRange m).filter (fun a ↦ dot5 (col5 F a) z == -1)
  constructor
  · rintro ⟨hc, hval⟩; obtain ⟨a, ha_eq⟩ := List.length_eq_one_iff.mp hc
    have hmem : ∀ a' : Fin m, a' ∈ xs ↔ a' = a := fun a' ↦ by simp [ha_eq]
    have ha := of_decide_eq_true (by simpa [xs] using (List.mem_filter.mp ((hmem a).mpr rfl)).2)
    refine ⟨a, by simpa [dot5_eq_sum, col5_eq_columnVec] using ha, fun a' hne ↦ ?_⟩
    have hnot : ¬ (dot5 (col5 F a') z == -1) = true := fun h ↦
      hne ((hmem a').mp (List.mem_filter.mpr ⟨List.mem_finRange a', h⟩))
    have hge := hval a'; simp only [beq_iff_eq] at hnot
    simp only [dot5_eq_sum, col5_eq_columnVec, columnVec_apply] at hge hnot; omega
  · rintro ⟨a, ha1, ha2⟩
    have hnd : xs.Nodup := (List.nodup_finRange m).filter _
    have ha_xs : a ∈ xs := List.mem_filter.mpr ⟨List.mem_finRange a,
      beq_iff_eq.mpr (by simpa [dot5_eq_sum, col5_eq_columnVec] using ha1)⟩
    have hall : ∀ a' ∈ xs, a' = a := fun a' ha' ↦ by
      by_contra hne; have h1 := beq_iff_eq.mp (List.mem_filter.mp ha').2
      have := ha2 a' hne; simp only [dot5_eq_sum, col5_eq_columnVec, columnVec_apply] at h1; omega
    refine ⟨?_, fun a' ↦ ?_⟩
    · rcases hxs : xs with _ | ⟨x, _ | ⟨y, ys⟩⟩
      · rw [hxs] at ha_xs; cases ha_xs
      · rfl
      · rw [hxs, List.nodup_cons] at hnd
        exact absurd ((hall x (hxs ▸ List.mem_cons_self)).trans
          (hall y (hxs ▸ List.mem_cons_of_mem _ List.mem_cons_self)).symm)
          fun h ↦ hnd.1 (h ▸ List.mem_cons_self)
    · rw [dot5_eq_sum, col5_eq_columnVec]; simp only [columnVec_apply]
      exact if h : a' = a then (h ▸ ha1).symm.le else by linarith [ha2 a' h]

/-- Computes total lattice point and facet-interior lattice point counts from verified
`sliceStats` across disjoint covering slices. -/
theorem lattice_counts_of_sliceStats {m K : ℕ}
    (F : Matrix (Fin 5) (Fin m) ℤ) {cols : List T5} (hcols : colsT F = cols)
    (slices : Fin K → List T5) (hnodup : ∀ k : Fin K, (slices k).Nodup)
    (hdisj : Pairwise fun k₁ k₂ ↦ List.Disjoint (slices k₁) (slices k₂))
    (hcov : ∀ z : Fin 5 → ℤ, (∀ a : Fin m, -1 ≤ dot5 (col5 F a) z) →
      ∃ k : Fin K, toT5 z ∈ slices k)
    (stats : List (ℕ × ℕ))
    (hstats : (List.finRange K).map (fun k ↦ sliceStats cols (slices k)) = stats) :
    Set.ncard {z : Fin 5 → ℤ | ∀ a : Fin m, -1 ≤ dot5 (col5 F a) z} = (stats.map Prod.fst).sum ∧
      ∑ a : Fin m, (Set.ncard {z : Fin 5 → ℤ | IsFacetIntLat F a z} : ℤ) =
        ((stats.map Prod.snd).sum : ℤ) := by
  classical
  let allT : List T5 := (List.finRange K).flatMap slices
  have hall_nodup : allT.Nodup := List.nodup_flatMap.mpr
    ⟨fun k _ ↦ hnodup k, (List.nodup_finRange K).imp fun hne ↦ hdisj hne⟩
  have hcard (p : T5 → Bool) :
      ((allT.filter p).toFinset.image ofT5).card =
        ((List.finRange K).map (fun k ↦ ((slices k).filter p).length)).sum := by
    rw [Finset.card_image_of_injective _ ofT5_injective,
      List.toFinset_card_of_nodup (hall_nodup.filter _)]
    simp only [allT, List.filter_flatMap, List.length_flatMap]
  have hc1 : (List.finRange K).map (fun k ↦ ((slices k).filter (isValidT (colsT F))).length) =
      stats.map Prod.fst := by
    simpa [List.map_map, Function.comp_def, sliceStats_eq, hcols] using
      congrArg (List.map Prod.fst) hstats
  have hc2 : (List.finRange K).map
      (fun k ↦ ((slices k).filter (isFacetIntT (colsT F))).length) = stats.map Prod.snd := by
    simpa [List.map_map, Function.comp_def, sliceStats_eq, hcols] using
      congrArg (List.map Prod.snd) hstats
  let pts : Finset (Fin 5 → ℤ) := (allT.filter (isValidT (colsT F))).toFinset.image ofT5
  have hpts_iff : ∀ z : Fin 5 → ℤ, z ∈ pts ↔ ∀ a : Fin m, -1 ≤ dot5 (col5 F a) z := fun z ↦ by
    simp only [pts, Finset.mem_image, List.mem_toFinset, List.mem_filter, allT,
      List.mem_flatMap, List.mem_finRange, true_and]
    exact ⟨fun ⟨t, ⟨_, hz⟩, htz⟩ ↦ htz ▸ (by rwa [← isValidT_iff, toT5_ofT5]),
      fun hz ↦ ⟨toT5 z, ⟨hcov z hz, (isValidT_iff F z).mpr hz⟩, ofT5_toT5 z⟩⟩
  have hcount : Set.ncard {z : Fin 5 → ℤ | ∀ a : Fin m, -1 ≤ dot5 (col5 F a) z} =
      (stats.map Prod.fst).sum := by
    rw [show {z : Fin 5 → ℤ | ∀ a : Fin m, -1 ≤ dot5 (col5 F a) z} = (pts : Set (Fin 5 → ℤ))
      from Set.ext fun z ↦ (hpts_iff z).symm, Set.ncard_coe_finset]
    exact (hcard _).trans (congrArg List.sum hc1)
  have hfac_ge {a : Fin m} {z : Fin 5 → ℤ} (ha : IsFacetIntLat F a z) :
      ∀ a' : Fin m, -1 ≤ dot5 (col5 F a') z := fun a' ↦ by
    rw [dot5_eq_sum, col5_eq_columnVec]; simp only [columnVec_apply]
    exact if h : a' = a then (h ▸ ha.1).symm.le else by linarith [ha.2 a' h]
  have hfac_eq (a : Fin m) : {z : Fin 5 → ℤ | IsFacetIntLat F a z} =
      ((pts.filter (IsFacetIntLat F a)) : Set (Fin 5 → ℤ)) := by
    ext z; simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, hpts_iff]
    exact ⟨fun ha ↦ ⟨hfac_ge ha, ha⟩, fun ⟨_, ha⟩ ↦ ha⟩
  have hfac_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m))
      (fun a ↦ pts.filter (IsFacetIntLat F a)) := fun a₁ _ a₂ _ hne ↦ by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro z h1 h2; linarith [(Finset.mem_filter.mp h1).2.1, (Finset.mem_filter.mp h2).2.2 a₁ hne]
  have himg_fac : pts.filter (fun z ↦ ∃ a : Fin m, IsFacetIntLat F a z) =
      (allT.filter (isFacetIntT (colsT F))).toFinset.image ofT5 := by
    ext z; simp only [Finset.mem_filter, hpts_iff, Finset.mem_image, List.mem_toFinset,
      List.mem_filter, allT, List.mem_flatMap, List.mem_finRange, true_and]
    refine ⟨fun ⟨hval, ha⟩ ↦ ⟨toT5 z, ⟨hcov z hval, (isFacetIntT_iff F z).mpr ha⟩, ofT5_toT5 z⟩,
      fun ⟨t, ⟨_, hfac⟩, htz⟩ ↦ ?_⟩
    subst htz; obtain ⟨a, ha1, ha2⟩ := (isFacetIntT_iff F (ofT5 t)).mp (by rwa [toT5_ofT5])
    exact ⟨hfac_ge ⟨ha1, ha2⟩, ⟨a, ha1, ha2⟩⟩
  refine ⟨hcount, ?_⟩
  have hnat : ∑ a : Fin m, Set.ncard {z : Fin 5 → ℤ | IsFacetIntLat F a z} =
      (stats.map Prod.snd).sum := by
    simp_rw [hfac_eq, Set.ncard_coe_finset]
    rw [← Finset.card_biUnion hfac_disj, show Finset.univ.biUnion
      (fun a : Fin m ↦ pts.filter (IsFacetIntLat F a)) =
      pts.filter (fun z ↦ ∃ a : Fin m, IsFacetIntLat F a z) from by ext z; simp, himg_fac]
    exact (hcard _).trans (congrArg List.sum hc2)
  exact_mod_cast hnat

/-- Expresses `numLatticePoints (polytopeOfMatrix V)` as `Set.ncard` via dual bounds. -/
theorem latticePointCount_dual_eq_ncard {m r : ℕ}
    {V : Matrix (Fin 5) (Fin m) ℤ} {Q : Matrix (Fin 5) (Fin r) ℤ}
    (hΔ : IsReflexivePolytope (isIntegralLattice_stdIncl 5) (polytopeOfMatrix V))
    (hpol : dualPolar (polytopeOfMatrix V) = primalPolytopeOfMatrix Q) :
    numLatticePoints (polytopeOfMatrix V) =
      Set.ncard {z : Fin 5 → ℤ | ∀ b : Fin r, -1 ≤ dot5 (col5 Q b) z} := by
  rw [numLatticePoints_def, latticePointCount_def]; let e := stdDotCharEquiv 5
  have himg : {m' : (Fin 5 → ℤ) →+ ℤ |
      dualCharacter (isIntegralLattice_stdIncl 5) m' ∈ polytopeOfMatrix V} =
      e '' {z : Fin 5 → ℤ | ∀ b : Fin r, -1 ≤ dot5 (col5 Q b) z} := by
    ext m'; obtain ⟨z, rfl⟩ := e.surjective m'
    simp only [e, mem_ofPred_eq, mem_image, (stdDotCharEquiv 5).injective.eq_iff, exists_eq_right]
    rw [stdDotCharEquiv_apply, ← stdDotEquiv_stdIncl, polytopeOfMatrix_def,
      (stdDotEquiv 5).injective.mem_set_image]
    exact mem_primalPolytopeOfMatrix_iff_forall_dual hΔ hpol z
  rw [himg, Set.ncard_image_of_injective _ e.injective]

/-- Expresses `dualPolar` lattice point count as `Set.ncard` via primal bounds. -/
theorem latticePointCount_primal_eq_ncard {m r : ℕ}
    {V : Matrix (Fin 5) (Fin m) ℤ} {Q : Matrix (Fin 5) (Fin r) ℤ}
    (hpol : dualPolar (polytopeOfMatrix V) = primalPolytopeOfMatrix Q) :
    latticePointCount (stdIncl 5) (dualPolar (polytopeOfMatrix V)) =
      Set.ncard {y : Fin 5 → ℤ | ∀ a : Fin m, -1 ≤ dot5 (col5 V a) y} := by
  rw [latticePointCount_def, hpol]; congr 1; ext y
  exact mem_primalPolytopeOfMatrix_iff_forall_primal hpol y

/-- Characterizes lattice points in `dualPolar Δ` via a verified computable slice check. -/
theorem dualPolar_lattice_mem_iff_of_check {m r K : ℕ}
    {V : Matrix (Fin 5) (Fin m) ℤ} {Q : Matrix (Fin 5) (Fin r) ℤ}
    {vs qs : List T5} (hvs : colsT V = vs) (hqs : colsT Q = qs)
    {Δ : Set (StrongDual ℝ (Fin 5 → ℝ))} (hΔ : Δ = polytopeOfMatrix V)
    (hpol : dualPolar Δ = primalPolytopeOfMatrix Q) (slices : Fin K → List T5)
    (hcov : ∀ y : Fin 5 → ℤ, (∀ a : Fin m, -1 ≤ dot5 (col5 V a) y) →
      ∃ k : Fin K, toT5 y ∈ slices k)
    (hpair : ∀ a : Fin m, ∀ b : Fin r, -1 ≤ dot5 (col5 V a) (col5 Q b))
    (hcheck : (List.finRange K).all (fun k ↦
      ((slices k).filter (isValidT vs)).all
        (fun t ↦ t == (0, 0, 0, 0, 0) || qs.contains t)) = true)
    (y : Fin 5 → ℤ) :
    stdIncl 5 y ∈ dualPolar Δ ↔ y = 0 ∨ y ∈ columnFinset Q := by
  rw [hpol, mem_primalPolytopeOfMatrix_iff_forall_primal (hΔ ▸ hpol)]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hcov y hy
    simp only [← hvs, ← hqs, List.all_eq_true, List.mem_finRange, List.mem_filter,
      Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, true_implies] at hcheck
    rcases hcheck k (toT5 y) ⟨hk, (isValidT_iff V y).mpr hy⟩ with h0 | hq
    · exact Or.inl (toT5_injective h0)
    · obtain ⟨b, hb⟩ := (mem_colsT_iff Q (toT5 y)).mp hq
      exact Or.inr (mem_columnFinset.mpr ⟨b, by rw [← col5_eq_columnVec, toT5_injective hb]⟩)
  · rintro (rfl | hy) a
    · simp [dot5_eq_sum]
    · obtain ⟨b, rfl⟩ := mem_columnFinset.mp hy; rw [← col5_eq_columnVec]; exact hpair a b

end Papers.arxiv_2306_06159

end
