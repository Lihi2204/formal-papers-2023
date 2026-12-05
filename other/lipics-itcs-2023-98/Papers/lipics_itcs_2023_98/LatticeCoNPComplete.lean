module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prayaag Venkat, "Efficient Algorithms for
   Certifying Lower Bounds on the Discrepancy of Random Matrices", lipics-itcs-2023-98, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.98. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_98.LatticeCoNP
public import Papers.lipics_itcs_2023_98.BanaszczykTransference
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.List.GetD

/-!
# Completeness of the polynomial-time `coNP` verifier for `GapSVP_{2k}`

Using Banaszczyk's transference theorem (`BanaszczykTransference.lean`) and Cramer's rule, this
module proves completeness with explicit polynomial binary-certificate length for the
polynomial-time `coNP` verifier `dualBasisVerifierInt` (`LatticeCoNP.lean`): whenever
`2 k r < λ₁(L)`, there exists a binary certificate `w` of length at most
`dualCertPoly.eval (encPair IntTable.enc encRat (vecToIntTable B, r)).length` accepted by
`dualBasisVerifierInt`.

## Main definitions

* `Papers.«lipics-itcs-2023-98».dualCertPoly`: explicit degree-4 polynomial bounding certificate
  length.

## Main results

* `Papers.«lipics-itcs-2023-98».dualBasisVerifierInt_complete`: completeness with polynomial
  certificate length for `2 k r < λ₁(L)`.
-/

public section

namespace Papers.lipics_itcs_2023_98

open Turing.MultiTapeTM Cslib.LinearAlgebra Cslib.Algorithms.LatticeReduction
open InnerProductSpace Module
open scoped IntTable RatTable RealInnerProductSpace

/-- Explicit polynomial upper bound on the binary certificate length for `dualBasisVerifierInt`. -/
noncomputable def dualCertPoly : Polynomial ℕ :=
  Polynomial.C 2000 * (Polynomial.X + 1) ^ 4

/-- Evaluation formula for `dualCertPoly`. -/
theorem dualCertPoly_eval (L : ℕ) : dualCertPoly.eval L = 2000 * (L + 1) ^ 4 := by
  simp [dualCertPoly]

private lemma leibniz_det_abs_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) {B : ℕ}
    (hB : ∀ i j, (A i j).natAbs ≤ B) :
    A.det.natAbs ≤ Nat.factorial k * B ^ k := by
  rw [Matrix.det_apply]
  have h1 : (∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i : Fin k, A (σ i) i).natAbs ≤
      ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ • ∏ i : Fin k, A (σ i) i).natAbs := by
    have htri := Finset.abs_sum_le_sum_abs
      (fun σ : Equiv.Perm (Fin k) => Equiv.Perm.sign σ • ∏ i : Fin k, A (σ i) i) Finset.univ
    have htri' :
        (((∑ σ : Equiv.Perm (Fin k),
            Equiv.Perm.sign σ • ∏ i : Fin k, A (σ i) i).natAbs : ℕ) : ℤ) ≤
        ((∑ σ : Equiv.Perm (Fin k),
            (Equiv.Perm.sign σ • ∏ i : Fin k, A (σ i) i).natAbs : ℕ) : ℤ) := by
      simpa only [Int.abs_eq_natAbs, Nat.cast_sum] using htri
    exact_mod_cast htri'
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign σ • ∏ i : Fin k, A (σ i) i).natAbs ≤ B ^ k := by
    intro σ
    have hsign : (Equiv.Perm.sign σ • ∏ i : Fin k, A (σ i) i).natAbs =
        (∏ i : Fin k, A (σ i) i).natAbs := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have hprod : ∀ s : Finset (Fin k),
        (∏ i ∈ s, A (σ i) i).natAbs = ∏ i ∈ s, (A (σ i) i).natAbs := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]
    rw [hsign, hprod]
    calc ∏ i : Fin k, (A (σ i) i).natAbs
        ≤ ∏ _i : Fin k, B := Finset.prod_le_prod fun i _ => hB (σ i) i
      _ = B ^ k := by simp
  calc (∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i : Fin k, A (σ i) i).natAbs
      ≤ ∑ _σ : Equiv.Perm (Fin k), B ^ k := h1.trans (Finset.sum_le_sum fun σ _ => hterm σ)
    _ = Fintype.card (Equiv.Perm (Fin k)) * B ^ k := by simp
    _ = Nat.factorial k * B ^ k := by rw [Fintype.card_perm, Fintype.card_fin]

private lemma adjugate_entry_abs_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) {B : ℕ}
    (hB : ∀ i j, (A i j).natAbs ≤ B) (hB1 : 1 ≤ B) (i j : Fin k) :
    (A.adjugate i j).natAbs ≤ Nat.factorial k * B ^ k := by
  rw [Matrix.adjugate_apply]
  refine leibniz_det_abs_le (A.updateRow j (Pi.single i 1)) fun r c => ?_
  by_cases hr : r = j
  · subst hr
    rw [Matrix.updateRow_self]
    by_cases hc : c = i
    · subst hc; simpa using hB1
    · simp [Pi.single_eq_of_ne hc]
  · rw [Matrix.updateRow_ne hr]
    exact hB r c

private lemma intTable_enc_bounds {k d : ℕ} (B : Vector (Vector ℤ d) k) (r : ℚ) :
    let L := (encPair IntTable.enc encRat (vecToIntTable B, r)).length
    k ≤ L ∧ d ≤ L ∧
      (∀ i : Fin k, ∀ c : Fin d, (B[i][c]).natAbs < 2 ^ L) ∧
      r.num.natAbs < 2 ^ L ∧ r.den < 2 ^ L := by
  intro L
  have hT_le : (IntTable.enc (vecToIntTable B)).length ≤ L :=
    length_le_encPair_left IntTable.enc encRat (vecToIntTable B, r)
  have hr_le : (encRat r).length ≤ L :=
    length_le_encPair_right IntTable.enc encRat (vecToIntTable B, r)
  have hT_eq : IntTable.enc (vecToIntTable B) =
      encPair encUnary (encPair encUnary (encList (encList encIntBin))) (k, d, vecToLists B) :=
    IntTable.enc_apply (vecToIntTable B)
  have hk_le : k ≤ L := by
    have h1 := length_le_encPair_left encUnary (encPair encUnary (encList (encList encIntBin)))
      (k, d, vecToLists B)
    rw [← hT_eq] at h1
    simpa [encUnary_apply] using h1.trans hT_le
  have hp2 : (encPair encUnary (encList (encList encIntBin)) (d, vecToLists B)).length ≤ L := by
    have h1 := length_le_encPair_right encUnary (encPair encUnary (encList (encList encIntBin)))
      (k, d, vecToLists B)
    rw [← hT_eq] at h1
    exact h1.trans hT_le
  have hd_le : d ≤ L := by
    have h1 := length_le_encPair_left encUnary (encList (encList encIntBin)) (d, vecToLists B)
    simpa [encUnary_apply] using h1.trans hp2
  have hrows_le : (encList (encList encIntBin) (vecToLists B)).length ≤ L :=
    (length_le_encPair_right encUnary _ (d, vecToLists B)).trans hp2
  refine ⟨hk_le, hd_le, fun i c => ?_,
    (natAbs_num_lt_two_pow_length_encRat r).trans_le (Nat.pow_le_pow_right (by omega) hr_le),
    (den_lt_two_pow_length_encRat r).trans_le (Nat.pow_le_pow_right (by omega) hr_le)⟩
  have hmem_row : B[i].toList ∈ vecToLists B := (mem_vecToLists B).2 ⟨i, rfl⟩
  have hrow_len : (encList encIntBin B[i].toList).length ≤ L :=
    (length_le_encList_of_mem _ hmem_row).trans hrows_le
  have hmem_z : B[i][c] ∈ B[i].toList := by
    have hc : (c : ℕ) < B[i].toList.length := by simp
    exact List.getElem_mem hc
  have hz_len : (encIntBin B[i][c]).length ≤ L :=
    (length_le_encList_of_mem _ hmem_z).trans hrow_len
  rw [length_encIntBin] at hz_len
  exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) (by omega))

private lemma dualCertPoly_arith_bound (L : ℕ) :
    let S := 4 * L * L + L + 6
    2 * (2 * (2 * (L * (2 * (L * (2 * S + 1)) + 1)) + 1 + L * (2 * S + 1)) + 1 +
      (2 * (L * (2 * (L * (2 * S + 1)) + 1)) + 1 + L * (2 * S + 1))) + 1 ≤
    2000 * (L + 1) ^ 4 := by
  intro S
  have hdiff : 2000 * (L + 1) ^ 4 =
      (2 * (2 * (2 * (L * (2 * (L * (2 * (4 * L * L + L + 6) + 1)) + 1)) + 1 +
        L * (2 * (4 * L * L + L + 6) + 1)) + 1 +
        (2 * (L * (2 * (L * (2 * (4 * L * L + L + 6) + 1)) + 1)) + 1 +
        L * (2 * (4 * L * L + L + 6) + 1))) + 1) +
      (1808 * L ^ 4 + 7904 * L ^ 3 + 11676 * L ^ 2 + 7910 * L + 1991) := by ring
  dsimp only [S]
  omega

/-- **Completeness of `dualBasisVerifierInt` with explicit polynomial certificate length**:
for any linearly independent `k × d` integer basis `B` (`k ≥ 1`) and `r ≥ 0`, if
`2 k r < λ₁(L)`, then there exists a binary certificate `w` of length at most
`dualCertPoly.eval (encPair IntTable.enc encRat (vecToIntTable B, r)).length` accepted by
`dualBasisVerifierInt`. -/
theorem dualBasisVerifierInt_complete {k d : ℕ} (hk : 1 ≤ k) (B : Vector (Vector ℤ d) k)
    (hli : LinearIndependent ℝ (realRows B)) (r : ℚ) (hr : 0 ≤ r)
    (hgap : 2 * (k : ℝ) * (r : ℝ) <
      ZLattice.minimum (Submodule.span ℤ (Set.range (realRows B)))) :
    ∃ w : List Bool,
      w.length ≤ dualCertPoly.eval (encPair IntTable.enc encRat (vecToIntTable B, r)).length ∧
      dualBasisVerifierInt ((vecToIntTable B, r), w) = true := by
  classical
  set L : Submodule ℤ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℤ (Set.range (realRows B))
  have hL_ne : L ≠ ⊥ := by
    intro hbot
    have hb0 : realRows B ⟨0, hk⟩ ∈ L := Submodule.subset_span ⟨⟨0, hk⟩, rfl⟩
    rw [hbot, Submodule.mem_bot] at hb0
    exact hli.ne_zero ⟨0, hk⟩ hb0
  have _ : DiscreteTopology L := discreteTopology_span_realRows B
  have hmin_ge_one : 1 ≤ ZLattice.minimum L := by
    obtain ⟨x, hxL, hx0, hxn⟩ := ZLattice.exists_norm_eq_minimum hL_ne
    rw [← hxn]
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hxL
    let v : Fin d → ℤ := ∑ j : Fin k, c j • rows B j
    have hv_eq : ∑ j : Fin k, c j • realRows B j = intToEuclidean v := by
      ext col
      rw [WithLp.ofLp_sum, Finset.sum_apply, intToEuclidean_eq_ratToEuclidean, ratToEuclidean_apply]
      simp [v, realRows_eq_intToEuclidean, intToEuclidean_eq_ratToEuclidean, ratToEuclidean_apply]
    have hv_ne : v ≠ 0 := fun h0 => hx0 (by rw [hv_eq, h0, map_zero])
    obtain ⟨col, hcol⟩ := Function.ne_iff.1 hv_ne
    have h1 : (1 : ℝ) ≤ |(v col : ℝ)| := by exact_mod_cast Int.one_le_abs hcol
    rw [hv_eq]
    exact h1.trans (abs_le_norm_intToEuclidean v col)
  have hmin_pos : 0 < ZLattice.minimum L := lt_of_lt_of_le zero_lt_one hmin_ge_one
  -- Apply Banaszczyk transference on the subspace spanned by `realRows B`.
  obtain ⟨w, hw_li, hw_span, hw_int, hw_norm⟩ :=
    banaszczyk_subspace_dual_vectors hk (realRows B) hli
  choose Z hZ using hw_int
  -- Form the integer Gram matrix `G` and its positive integer determinant `Δ`.
  let G : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => dotProduct (rows B i) (rows B j)
  have hGdet_eq : (G.det : ℝ) = gramPrefixDet (realRows B) k := by
    rw [gramPrefixDet_eq_det (realRows B) le_rfl,
      show (G.det : ℝ) = ((Int.castRingHom ℝ).mapMatrix G).det from
        RingHom.map_det (Int.castRingHom ℝ) G]
    congr 1
    ext i j
    simp [G, Matrix.gram_apply, inner_realRows]
  have hGdet_pos : 0 < G.det := by
    have := gramPrefixDet_pos hli k
    exact_mod_cast (hGdet_eq.symm ▸ this)
  let Δ : ℕ := G.det.toNat
  have hΔ_cast : (Δ : ℤ) = G.det := Int.toNat_of_nonneg hGdet_pos.le
  have hΔ_pos : 1 ≤ Δ := by omega
  have hΔ_real : (Δ : ℝ) = gramPrefixDet (realRows B) k := by
    rw [← hGdet_eq, ← hΔ_cast, Int.cast_natCast]
  -- Express `Δ • w i` as an integer vector `Wvec i : Fin d → ℤ` via Cramer's rule on `G`.
  let U : Fin k → Fin k → ℤ := fun i => G.adjugate.mulVec (fun j => Z i j)
  let Wvec : Fin k → Fin d → ℤ := fun i => ∑ l : Fin k, U i l • rows B l
  have hWvec_eq : ∀ i : Fin k, (Δ : ℝ) • w i = intToEuclidean (Wvec i) := by
    intro i
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hw_span i)
    have hGc : ((Int.castRingHom ℝ).mapMatrix G).mulVec c = fun j => (Z i j : ℝ) := by
      ext j
      have h1 := hZ i j
      rw [← hc, sum_inner] at h1
      change ∑ l : Fin k, ((Int.castRingHom ℝ).mapMatrix G) j l * c l = (Z i j : ℝ)
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom, G, Matrix.of_apply]
      have h2 : ∑ l : Fin k, ((dotProduct (rows B j) (rows B l) : ℤ) : ℝ) * c l =
          ∑ l : Fin k, c l * ⟪realRows B l, realRows B j⟫ := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [inner_realRows, dotProduct_comm, mul_comm]
      rw [h2]
      simpa [inner_smul_left] using h1
    have hUcast : ∀ l : Fin k, (U i l : ℝ) = (Δ : ℝ) * c l := by
      intro l
      have h1 : ((Int.castRingHom ℝ).mapMatrix G.adjugate).mulVec
          (((Int.castRingHom ℝ).mapMatrix G).mulVec c) = (G.det : ℝ) • c := by
        rw [Matrix.mulVec_mulVec, ← map_mul, Matrix.adjugate_mul]
        have hmap_smul : (Int.castRingHom ℝ).mapMatrix (G.det • (1 : Matrix (Fin k) (Fin k) ℤ)) =
            (G.det : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
          ext a b
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul, Int.coe_castRingHom]
          split_ifs <;> simp
        rw [hmap_smul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hGc] at h1
      have hl := congrFun h1 l
      simp only [Pi.smul_apply, smul_eq_mul] at hl
      rw [← hΔ_cast, Int.cast_natCast] at hl
      rw [← hl]
      simp [U, Matrix.mulVec, dotProduct]
    rw [← hc, Finset.smul_sum]
    have hsum : intToEuclidean (Wvec i) = ∑ l : Fin k, (U i l : ℝ) • realRows B l := by
      ext col
      rw [WithLp.ofLp_sum, Finset.sum_apply, intToEuclidean_eq_ratToEuclidean, ratToEuclidean_apply]
      simp [Wvec, realRows_eq_intToEuclidean, intToEuclidean_eq_ratToEuclidean,
        ratToEuclidean_apply]
    rw [hsum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul, hUcast l]
  -- Prove `Z` is invertible over `ℝ`, hence `Z.det ≠ 0`.
  have hZdet_ne : (Matrix.of Z).det ≠ 0 := by
    intro hdet0
    have hdetR : ((Int.castRingHom ℝ).mapMatrix (Matrix.of Z)).det = 0 := by
      rw [← RingHom.map_det (Int.castRingHom ℝ), hdet0, map_zero]
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetR
    let x : EuclideanSpace ℝ (Fin d) := ∑ j : Fin k, v j • realRows B j
    have hx_mem : x ∈ Submodule.span ℝ (Set.range (realRows B)) :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hspan_eq : Submodule.span ℝ (Set.range w) =
        Submodule.span ℝ (Set.range (realRows B)) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hw_span i
      · rw [finrank_span_eq_card hw_li, finrank_span_eq_card hli]
    have hx_orth : ∀ i : Fin k, ⟪w i, x⟫ = 0 := by
      intro i
      rw [show x = ∑ j : Fin k, v j • realRows B j from rfl, inner_sum]
      have hi := congrFun hv0 i
      simpa [Matrix.mulVec, dotProduct, inner_smul_right, hZ i, mul_comm] using hi
    have hx_orth_span : x ∈ (Submodule.span ℝ (Set.range w))ᗮ := by
      rw [Submodule.mem_orthogonal']
      intro u hu
      refine Submodule.span_induction ?_ (inner_zero_right _)
        (fun _ _ _ _ ha hb => by rw [inner_add_right, ha, hb, add_zero])
        (fun _ _ _ ha => by rw [inner_smul_right, ha, mul_zero]) hu
      rintro _ ⟨i, rfl⟩
      rw [real_inner_comm]
      exact hx_orth i
    have hx0 : x = 0 := by
      rw [hspan_eq] at hx_orth_span
      exact Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint _) x hx_mem hx_orth_span
    exact hv_ne (funext fun j => Fintype.linearIndependent_iff.1 hli v hx0 j)
  let Zmat : Matrix (Fin k) (Fin k) ℤ := Matrix.of Z
  let dv : ℕ := Zmat.det.natAbs
  have hdv_pos : 1 ≤ dv := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hZdet_ne)
  let sgn : ℤ := if Zmat.det < 0 then -1 else 1
  have hsgn_det : sgn * Zmat.det = (dv : ℤ) := by
    dsimp only [sgn, dv]
    by_cases hneg : Zmat.det < 0
    · simp only [hneg, ↓reduceIte, neg_one_mul]
      rw [← Int.abs_eq_natAbs, abs_of_neg hneg]
    · simp only [hneg, ↓reduceIte, one_mul]
      rw [← Int.abs_eq_natAbs, abs_of_nonneg (not_lt.1 hneg)]
  let Vvec : Fin k → Fin k → ℤ := fun l j => sgn * Zmat.adjugate j l
  -- Assemble the raw certificate `cert`.
  let cert : RawDualCert :=
    ((List.ofFn fun i : Fin k => List.ofFn fun c : Fin d => encodeSignedInt (Wvec i c),
      List.ofFn fun _ : Fin k => Δ - 1),
     (List.ofFn fun l : Fin k => List.ofFn fun j : Fin k => encodeSignedInt (Vvec l j),
      List.ofFn fun _ : Fin k => dv - 1))
  -- Verify `dualBasisCheckInt (vecToIntTable B, r) cert = true`.
  have hWint_eq : decodeIntMatrix cert.1.1 =
      List.ofFn fun i : Fin k => List.ofFn fun c : Fin d => Wvec i c :=
    decodeIntMatrix_ofFn Wvec
  have hVint_eq : decodeIntMatrix cert.2.1 =
      List.ofFn fun l : Fin k => List.ofFn fun j : Fin k => Vvec l j :=
    decodeIntMatrix_ofFn Vvec
  have hWden_get : ∀ i : Fin k, cert.1.2.getD i 0 + 1 = Δ := by
    intro i
    have hi : (i : ℕ) < (List.ofFn fun _ : Fin k => Δ - 1).length := by simp
    simp only [cert, List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
    omega
  have hVden_get : ∀ l : Fin k, cert.2.2.getD l 0 + 1 = dv := by
    intro l
    have hl : (l : ℕ) < (List.ofFn fun _ : Fin k => dv - 1).length := by simp
    simp only [cert, List.getD_eq_getElem _ _ hl, List.getElem_ofFn]
    omega
  have hdot_WB : ∀ i j : Fin k,
      dotIntList ((decodeIntMatrix cert.1.1).getD i []) ((vecToLists B).getD j []) =
        (Δ : ℤ) * Z i j := by
    intro i j
    have hWi : (decodeIntMatrix cert.1.1).getD i [] = List.ofFn (fun c : Fin d => Wvec i c) := by
      rw [hWint_eq, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    have hBj : (vecToLists B).getD j [] = B[j].toList := vecToLists_getD B j
    rw [hWi, hBj, dotIntList_eq_dotProduct (d := d) (by simp) (by simp)]
    have hdot_eq :
        dotProduct (fun c : Fin d => (List.ofFn (fun c' : Fin d => Wvec i c')).getD c 0)
          (fun c : Fin d => B[j].toList.getD c 0) =
        dotProduct (Wvec i) (rows B j) := by
      congr 1
      · funext c; rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
      · funext c; rw [List.getD_eq_getElem _ _ (by simp), rows_apply]; simp
    rw [hdot_eq]
    apply Int.cast_injective (α := ℝ)
    have h1 : inner ℝ (intToEuclidean (Wvec i)) (realRows B j) =
        ((dotProduct (Wvec i) (rows B j) : ℤ) : ℝ) := by
      rw [realRows_eq_intToEuclidean, intToEuclidean_eq_ratToEuclidean,
        intToEuclidean_eq_ratToEuclidean, inner_ratToEuclidean]
      simp [dotProduct]
    rw [← h1, ← hWvec_eq i, real_inner_smul_left, hZ i j]
    push_cast; ring
  have hcheck : dualBasisCheckInt (vecToIntTable B, r) cert = true := by
    have hwfB := wellFormed_vecToIntTable B
    refine dualBasisCheckInt_eq_true
      (by rw [numRows_vecToIntTable]; exact hk) hr hwfB.1 hwfB.2
      (by rw [numRows_vecToIntTable, hWint_eq]; simp)
      (fun row hrow => by
        rw [numCols_vecToIntTable]
        rw [hWint_eq] at hrow; obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hrow; simp)
      (by rw [numRows_vecToIntTable]; simp [cert])
      (by rw [numRows_vecToIntTable, hVint_eq]; simp)
      (fun row hrow => by
        rw [numRows_vecToIntTable]
        rw [hVint_eq] at hrow; obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hrow; simp)
      (by rw [numRows_vecToIntTable]; simp [cert]) ?_ ?_ ?_
    · rw [numRows_vecToIntTable, rows_vecToIntTable]
      intro i hi j hj
      let ifin : Fin k := ⟨i, hi⟩; let jfin : Fin k := ⟨j, hj⟩
      rw [show i = (ifin : ℕ) from rfl, show j = (jfin : ℕ) from rfl, hWden_get ifin,
        hdot_WB ifin jfin]
      exact dividesInt_mul_left Δ hΔ_pos (Z ifin jfin)
    · rw [numRows_vecToIntTable, rows_vecToIntTable]
      intro i hi l hl
      let ifin : Fin k := ⟨i, hi⟩; let lfin : Fin k := ⟨l, hl⟩
      rw [show i = (ifin : ℕ) from rfl, show l = (lfin : ℕ) from rfl,
        hWden_get ifin, hVden_get lfin]
      have hlist :
          ((List.range k).map fun j =>
            exactDivInt (dotIntList ((decodeIntMatrix cert.1.1).getD ifin [])
              ((vecToLists B).getD j [])) Δ *
            ((decodeIntMatrix cert.2.1).getD lfin []).getD j 0) =
          List.ofFn fun j : Fin k => Z ifin j * Vvec lfin j := by
        apply List.ext_getElem (by simp)
        intro j hj _
        simp only [List.length_map, List.length_range] at hj
        let jfin : Fin k := ⟨j, hj⟩
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
        have hdot' : dotIntList ((decodeIntMatrix cert.1.1).getD ifin [])
            ((vecToLists B).getD j []) = (Δ : ℤ) * Z ifin jfin := hdot_WB ifin jfin
        rw [hdot']
        have hq : exactDivInt ((Δ : ℤ) * Z ifin jfin) Δ = Z ifin jfin := by
          have hmul := exactDivInt_mul_eq (dividesInt_mul_left Δ hΔ_pos (Z ifin jfin))
          have hΔ0 : (Δ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          exact mul_right_cancel₀ hΔ0 (by linarith)
        have hrowV : (decodeIntMatrix cert.2.1).getD lfin [] =
            List.ofFn (fun j' : Fin k => Vvec lfin j') := by
          rw [hVint_eq, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
        have hv : ((decodeIntMatrix cert.2.1).getD lfin []).getD j 0 = Vvec lfin jfin := by
          rw [hrowV, List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_ofFn]
        rw [hq, hv]
      rw [hlist, list_sum_ofFn']
      have hmul_adj : (∑ j : Fin k, Z ifin j * Vvec lfin j) =
          sgn * ((Zmat * Zmat.adjugate) ifin lfin) := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Vvec, Zmat]; ring
      rw [hmul_adj, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hil : i = l
      · have hfeq : ifin = lfin := Fin.ext hil
        simp [hfeq, hsgn_det]
      · have hfeq : ifin ≠ lfin := fun h => hil (congrArg Fin.val h)
        simp [hfeq, ifin, lfin, hil]
    · rw [numRows_vecToIntTable]
      intro i hi
      let ifin : Fin k := ⟨i, hi⟩
      rw [show i = (ifin : ℕ) from rfl, hWden_get ifin]
      have hWi : (decodeIntMatrix cert.1.1).getD ifin [] =
          List.ofFn (fun c : Fin d => Wvec ifin c) := by
        rw [hWint_eq, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
      rw [hWi, dotIntList_eq_dotProduct (d := d) (by simp) (by simp)]
      have hdot_eq :
          dotProduct (fun c : Fin d => (List.ofFn (fun c' : Fin d => Wvec ifin c')).getD c 0)
            (fun c : Fin d => (List.ofFn (fun c' : Fin d => Wvec ifin c')).getD c 0) =
          dotProduct (Wvec ifin) (Wvec ifin) := by
        congr 1 <;> (funext c; rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn])
      rw [hdot_eq]
      have hwr : ‖w ifin‖ * (r : ℝ) < 1 := by
        have h1 : ‖w ifin‖ ≤ 2 * (k : ℝ) / ZLattice.minimum L := hw_norm ifin
        have hrR : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        calc ‖w ifin‖ * (r : ℝ)
            ≤ (2 * (k : ℝ) / ZLattice.minimum L) * (r : ℝ) := mul_le_mul_of_nonneg_right h1 hrR
          _ = (2 * (k : ℝ) * (r : ℝ)) / ZLattice.minimum L := by ring
          _ < 1 := (div_lt_one hmin_pos).mpr hgap
      have hwr_sq : (‖w ifin‖ * (r : ℝ)) ^ 2 < 1 := by
        have h0 : 0 ≤ ‖w ifin‖ * (r : ℝ) := mul_nonneg (norm_nonneg _) (by exact_mod_cast hr)
        nlinarith
      have hnorm_W : ((dotProduct (Wvec ifin) (Wvec ifin) : ℤ) : ℝ) =
          (Δ : ℝ) ^ 2 * ‖w ifin‖ ^ 2 := by
        rw [← norm_sq_intToEuclidean, ← hWvec_eq ifin, norm_smul, mul_pow,
          Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have hr_eq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by exact_mod_cast (Rat.num_div_den r).symm
      have hden_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.den_pos
      have hΔ_posR : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ_pos
      have hineqR : ((dotProduct (Wvec ifin) (Wvec ifin) : ℤ) : ℝ) * ((r.num : ℝ) * (r.num : ℝ)) <
          ((Δ : ℝ) * (Δ : ℝ)) * ((r.den : ℝ) * (r.den : ℝ)) := by
        rw [hnorm_W]
        have h1 : ‖w ifin‖ ^ 2 * (r.num : ℝ) ^ 2 < (r.den : ℝ) ^ 2 := by
          rw [mul_pow, hr_eq, div_pow, ← mul_div_assoc, div_lt_one (pow_pos hden_pos 2)] at hwr_sq
          exact hwr_sq
        have h2 := mul_lt_mul_of_pos_left h1 (pow_pos hΔ_posR 2)
        nlinarith [show (r.num : ℝ) ^ 2 = (r.num : ℝ) * (r.num : ℝ) from sq _,
          show (Δ : ℝ) ^ 2 = (Δ : ℝ) * (Δ : ℝ) from sq _,
          show (r.den : ℝ) ^ 2 = (r.den : ℝ) * (r.den : ℝ) from sq _]
      exact_mod_cast hineqR
  -- Now bound `(frame (encRawDualCert cert)).length ≤ dualCertPoly.eval Lenc`.
  set Lenc := (encPair IntTable.enc encRat (vecToIntTable B, r)).length
  obtain ⟨hk_le, hd_le, hB_ent, -, -⟩ := intTable_enc_bounds B r
  have hrow_sq_le : ∀ i : Fin k, ‖realRows B i‖ ^ 2 ≤ ((2 : ℝ) ^ (3 * Lenc)) := by
    intro i
    rw [norm_sq_realRows, dotProduct]
    have hterm : ∀ c : Fin d, ((rows B i c * rows B i c : ℤ) : ℝ) ≤ (2 : ℝ) ^ (2 * Lenc) := by
      intro c
      have h1 : ((B[i][c]).natAbs : ℝ) ≤ (2 : ℝ) ^ Lenc := by exact_mod_cast (hB_ent i c).le
      have hsq : ((rows B i c * rows B i c : ℤ) : ℝ) = ((B[i][c]).natAbs : ℝ) ^ 2 := by
        rw [rows_apply, Int.cast_mul, ← sq, ← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs,
          Int.cast_natCast]
      rw [hsq, show (2 : ℝ) ^ (2 * Lenc) = ((2 : ℝ) ^ Lenc) ^ 2 by rw [← pow_mul, mul_comm]]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    have hd_pow : (d : ℝ) ≤ (2 : ℝ) ^ Lenc := by
      have : d < 2 ^ Lenc := hd_le.trans_lt Nat.lt_two_pow_self
      exact_mod_cast this.le
    calc ((∑ c : Fin d, rows B i c * rows B i c : ℤ) : ℝ)
        = ∑ c : Fin d, ((rows B i c * rows B i c : ℤ) : ℝ) := by simp
      _ ≤ ∑ _c : Fin d, (2 : ℝ) ^ (2 * Lenc) := Finset.sum_le_sum fun c _ => hterm c
      _ = (d : ℝ) * (2 : ℝ) ^ (2 * Lenc) := by simp
      _ ≤ (2 : ℝ) ^ Lenc * (2 : ℝ) ^ (2 * Lenc) :=
          mul_le_mul_of_nonneg_right hd_pow (by positivity)
      _ = (2 : ℝ) ^ (3 * Lenc) := by rw [← pow_add]; congr 1; ring
  have hΔ_le : Δ ≤ 2 ^ (3 * Lenc * Lenc) := by
    have h1 : (Δ : ℝ) ≤ ((2 : ℝ) ^ (3 * Lenc)) ^ k :=
      hΔ_real ▸ gramPrefixDet_le hrow_sq_le le_rfl
    have h2 : ((2 : ℝ) ^ (3 * Lenc)) ^ k ≤ (2 : ℝ) ^ (3 * Lenc * Lenc) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hk_le)
    exact_mod_cast (h1.trans h2)
  have hΔ_size : (Δ - 1).size ≤ 3 * Lenc * Lenc + 1 :=
    Nat.size_le.mpr (((Nat.sub_le Δ 1).trans hΔ_le).trans_lt
      (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)))
  have hw_le_2k : ∀ i : Fin k, ‖w i‖ ≤ 2 * (k : ℝ) := fun i =>
    (hw_norm i).trans (div_le_self (by positivity) hmin_ge_one)
  have hWvec_size : ∀ (i : Fin k) (c : Fin d),
      (Wvec i c).natAbs.size ≤ 3 * Lenc * Lenc + Lenc + 3 := by
    intro i c
    refine nat_size_le_of_cast_lt_two_pow ?_
    have hcoord : ((Wvec i c).natAbs : ℝ) ≤ (Δ : ℝ) * (2 * (k : ℝ)) := by
      have h1 : ((Wvec i c).natAbs : ℝ) = |(Wvec i c : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [h1]
      calc |(Wvec i c : ℝ)| ≤ ‖intToEuclidean (Wvec i)‖ := abs_le_norm_intToEuclidean _ c
        _ = (Δ : ℝ) * ‖w i‖ := by
            rw [← hWvec_eq i, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        _ ≤ (Δ : ℝ) * (2 * (k : ℝ)) := mul_le_mul_of_nonneg_left (hw_le_2k i) (Nat.cast_nonneg _)
    have h2k : 2 * (k : ℝ) < (2 : ℝ) ^ (Lenc + 1) := by
      have hlt1 : k < 2 ^ Lenc := hk_le.trans_lt Nat.lt_two_pow_self
      have hlt2 : 2 * k < 2 ^ (Lenc + 1) := by rw [Nat.pow_succ]; linarith
      exact_mod_cast hlt2
    have hΔR : (Δ : ℝ) ≤ (2 : ℝ) ^ (3 * Lenc * Lenc) := by exact_mod_cast hΔ_le
    calc ((Wvec i c).natAbs : ℝ)
        ≤ (2 : ℝ) ^ (3 * Lenc * Lenc) * (2 : ℝ) ^ (Lenc + 1) :=
          hcoord.trans (mul_le_mul hΔR h2k.le (by positivity) (by positivity))
      _ = (2 : ℝ) ^ (3 * Lenc * Lenc + Lenc + 1) := by rw [← pow_add]; ring_nf
      _ < (2 : ℝ) ^ (3 * Lenc * Lenc + Lenc + 3) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hZ_abs : ∀ i j : Fin k, (Z i j).natAbs ≤ 2 ^ (3 * Lenc + 1) := by
    intro i j
    have hcs : |(Z i j : ℝ)| ≤ ‖w i‖ * ‖realRows B j‖ := by
      rw [← hZ i j]
      simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (w i) (realRows B j)
    have hbj : ‖realRows B j‖ ≤ (2 : ℝ) ^ (2 * Lenc) := by
      have h1 : ‖realRows B j‖ ^ 2 ≤ ((2 : ℝ) ^ (2 * Lenc)) ^ 2 := by
        rw [← pow_mul, show 2 * Lenc * 2 = 4 * Lenc by ring]
        exact (hrow_sq_le j).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
    have h2k : 2 * (k : ℝ) ≤ (2 : ℝ) ^ (Lenc + 1) := by
      have hlt1 : k < 2 ^ Lenc := hk_le.trans_lt Nat.lt_two_pow_self
      have hle2 : 2 * k ≤ 2 ^ (Lenc + 1) := by rw [Nat.pow_succ]; linarith
      exact_mod_cast hle2
    have h1 : ((Z i j).natAbs : ℝ) ≤ (2 : ℝ) ^ (3 * Lenc + 1) := by
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
      calc |(Z i j : ℝ)| ≤ (2 * (k : ℝ)) * (2 : ℝ) ^ (2 * Lenc) :=
            hcs.trans (mul_le_mul (hw_le_2k i) hbj (norm_nonneg _) (by positivity))
        _ ≤ (2 : ℝ) ^ (Lenc + 1) * (2 : ℝ) ^ (2 * Lenc) :=
            mul_le_mul_of_nonneg_right h2k (by positivity)
        _ = (2 : ℝ) ^ (3 * Lenc + 1) := by rw [← pow_add]; congr 1; ring
    exact_mod_cast h1
  have hfac_pow : Nat.factorial k * (2 ^ (3 * Lenc + 1)) ^ k ≤ 2 ^ (4 * Lenc * Lenc + Lenc) := by
    have hfac : Nat.factorial k ≤ k ^ k := Nat.factorial_le_pow k
    have hk2 : k ≤ 2 ^ Lenc := hk_le.trans Nat.lt_two_pow_self.le
    calc Nat.factorial k * (2 ^ (3 * Lenc + 1)) ^ k
        ≤ (2 ^ Lenc) ^ k * (2 ^ (3 * Lenc + 1)) ^ k :=
          Nat.mul_le_mul_right _ (hfac.trans (Nat.pow_le_pow_left hk2 k))
      _ = 2 ^ (k * (4 * Lenc + 1)) := by
          rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
          congr 1; ring
      _ ≤ 2 ^ (4 * Lenc * Lenc + Lenc) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          calc k * (4 * Lenc + 1) ≤ Lenc * (4 * Lenc + 1) := Nat.mul_le_mul_right _ hk_le
            _ = 4 * Lenc * Lenc + Lenc := by ring
  have hdv_size : (dv - 1).size ≤ 4 * Lenc * Lenc + Lenc + 1 := by
    have hdv_le : dv ≤ Nat.factorial k * (2 ^ (3 * Lenc + 1)) ^ k :=
      leibniz_det_abs_le Zmat hZ_abs
    exact Nat.size_le.mpr (((Nat.sub_le dv 1).trans (hdv_le.trans hfac_pow)).trans_lt
      (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)))
  have hVvec_size : ∀ l j : Fin k, (Vvec l j).natAbs.size ≤ 4 * Lenc * Lenc + Lenc + 1 := by
    intro l j
    have hadj : (Vvec l j).natAbs ≤ Nat.factorial k * (2 ^ (3 * Lenc + 1)) ^ k := by
      have hs : sgn.natAbs = 1 := by dsimp only [sgn]; split_ifs <;> decide
      rw [show (Vvec l j).natAbs = sgn.natAbs * (Zmat.adjugate j l).natAbs from Int.natAbs_mul _ _,
        hs, one_mul]
      exact adjugate_entry_abs_le Zmat hZ_abs Nat.one_le_two_pow j l
    exact Nat.size_le.mpr ((hadj.trans hfac_pow).trans_lt
      (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)))
  -- Compute encoding length bound for `frame (encRawDualCert cert)`.
  have h3le4 : 3 * Lenc * Lenc ≤ 4 * Lenc * Lenc :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  set S : ℕ := 4 * Lenc * Lenc + Lenc + 6
  have hlen_signed : ∀ z : ℤ, z.natAbs.size ≤ 4 * Lenc * Lenc + Lenc + 3 →
      (encRawSignedInt (encodeSignedInt z)).length ≤ S := by
    intro z hz
    rw [length_encRawSignedInt_encodeSignedInt]
    omega
  have hlen_W : (encList (encList encRawSignedInt) cert.1.1).length ≤
      Lenc * (2 * (Lenc * (2 * S + 1)) + 1) := by
    refine (length_encList_le (encList encRawSignedInt) cert.1.1
      (b := Lenc * (2 * S + 1)) fun row hrow => ?_).trans ?_
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hrow
      refine (length_encList_le encRawSignedInt _ (b := S) fun p hp => ?_).trans ?_
      · obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hp
        have hsz : (Wvec i c).natAbs.size ≤ 4 * Lenc * Lenc + Lenc + 3 :=
          (hWvec_size i c).trans (by omega)
        exact hlen_signed _ hsz
      · rw [List.length_ofFn]; exact Nat.mul_le_mul_right _ hd_le
    · dsimp only [cert]; rw [List.length_ofFn]; exact Nat.mul_le_mul_right _ hk_le
  have hlen_Wden : (encList encNat cert.1.2).length ≤ Lenc * (2 * S + 1) := by
    refine (length_encList_le encNat cert.1.2 (b := S) fun a ha => ?_).trans ?_
    · obtain ⟨_, rfl⟩ := List.mem_ofFn.1 ha
      rw [encNat_apply, Nat.size_eq_bits_len]
      dsimp only [S]; omega
    · dsimp only [cert]; rw [List.length_ofFn]; exact Nat.mul_le_mul_right _ hk_le
  have hlen_V : (encList (encList encRawSignedInt) cert.2.1).length ≤
      Lenc * (2 * (Lenc * (2 * S + 1)) + 1) := by
    refine (length_encList_le (encList encRawSignedInt) cert.2.1
      (b := Lenc * (2 * S + 1)) fun row hrow => ?_).trans ?_
    · obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hrow
      refine (length_encList_le encRawSignedInt _ (b := S) fun p hp => ?_).trans ?_
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
        exact hlen_signed _ ((hVvec_size l j).trans (by omega))
      · rw [List.length_ofFn]; exact Nat.mul_le_mul_right _ hk_le
    · dsimp only [cert]; rw [List.length_ofFn]; exact Nat.mul_le_mul_right _ hk_le
  have hlen_Vden : (encList encNat cert.2.2).length ≤ Lenc * (2 * S + 1) := by
    refine (length_encList_le encNat cert.2.2 (b := S) fun a ha => ?_).trans ?_
    · obtain ⟨_, rfl⟩ := List.mem_ofFn.1 ha
      rw [encNat_apply, Nat.size_eq_bits_len]
      dsimp only [S]; omega
    · dsimp only [cert]; rw [List.length_ofFn]; exact Nat.mul_le_mul_right _ hk_le
  refine ⟨frame (encRawDualCert cert), ?_, ?_⟩
  · rw [length_frame_encRawDualCert cert, dualCertPoly_eval]
    have hbound1 := dualCertPoly_arith_bound Lenc
    dsimp only at hbound1
    dsimp only [S] at hlen_W hlen_Wden hlen_V hlen_Vden
    omega
  · rw [dualBasisVerifierInt_frame, hcheck]

end Papers.lipics_itcs_2023_98
