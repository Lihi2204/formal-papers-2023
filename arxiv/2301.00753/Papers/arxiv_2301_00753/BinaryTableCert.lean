module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Khalil Shivji, "Polynomial
   representation of additive cyclic codes and new quantum codes", arXiv:2301.00753 (v1),
   https://arxiv.org/abs/2301.00753. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00753.BinaryPolyCert
public import Papers.arxiv_2301_00753.NearlySelfOrthogonalParameter

import Mathlib.Algebra.CharP.Two

/-!
# Symplectic Orthogonality and Hyperbolic-Pair Certificates for Section 5 Tables

Verified algebraic certificates for Section 5 binary additive cyclic codes:
1. Self-orthogonality (`e(C) = 0`): `polyNearlySelfOrthogonalParam_eq_zero_of_bool_cert`.
2. Upper bound on `e(C)` via verified self-orthogonal subcodes `D ≤ C ⊓ C^{⊥_s}`:
   `finrank_inf_dual_ge_of_bool_cert`.
3. Lower bound on `e(C)` via verified orthogonal hyperbolic pairs in `C`:
   `polyNearlySelfOrthogonalParam_ge_of_bool_cert`.
4. Transport lemmas between `PolyQuot F n` and `Fin n → F`:
   `finrank_map_cyclicQuotSymm`, `nearlySelfOrthogonalParam_map_cyclicQuotSymm`.
-/

public section

open Finset Polynomial Submodule

namespace Papers.arxiv_2301_00753

attribute [local instance] zmodPolyModulePolyQuot

section SymplecticCertProofs

theorem polySympForm_fpSpan_of_eq {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n : ℕ} [NeZero n]
    (g₁ g₂ g₁' g₂' : ℕ)
    (horth : mkPolyQuot n (ofNatPoly g₂) * polyInvQuot n (mkPolyQuot n (ofNatPoly g₁')) -
      mkPolyQuot n (ofNatPoly g₁) * polyInvQuot n (mkPolyQuot n (ofNatPoly g₂')) = 0) :
    let c := liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly g₁)) +
      mkPolyQuot n (Polynomial.C ω) * liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly g₂))
    let c' := liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly g₁')) +
      mkPolyQuot n (Polynomial.C ω) * liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly g₂'))
    ∀ x ∈ fpSpan (p := 2) c, ∀ y ∈ fpSpan (p := 2) c', polySympForm 2 F ω n x y = 0 := by
  intro c c' x hx y hy
  rcases Submodule.mem_span_singleton.mp hx with ⟨P, rfl⟩
  rcases Submodule.mem_span_singleton.mp hy with ⟨Q, rfl⟩
  have hbase : ∀ i : Fin n, polySympForm 2 F ω n c (mkPolyQuot n (X ^ (i : ℕ)) * c') = 0 := by
    intro i
    exact (polySympForm_mul_X_pow_eq_coeff (mkPolyQuot n (ofNatPoly g₁))
      (mkPolyQuot n (ofNatPoly g₂)) (mkPolyQuot n (ofNatPoly g₁'))
      (mkPolyQuot n (ofNatPoly g₂')) i).trans (by
        rw [horth, map_zero]; rfl)
  have hright : ∀ R : (ZMod 2)[X], polySympForm 2 F ω n c (R • c') = 0 := by
    intro R
    induction R using Polynomial.induction_on' with
    | add R₁ R₂ ih₁ ih₂ => rw [add_smul, map_add, ih₁, ih₂, add_zero]
    | monomial m a =>
      have hsm : (Polynomial.monomial m a : (ZMod 2)[X]) • c' =
          a • (mkPolyQuot n (X ^ m) * c') := by
        obtain ⟨U, hU⟩ := Ideal.Quotient.mk_surjective c'
        rw [← Polynomial.C_mul_X_pow_eq_monomial, zmodPoly_smul_def, ← hU, mkPolyQuot_apply,
          Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          ← map_mul, ← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply (ZMod 2) F F[X], ← Algebra.smul_def, smul_mul_assoc]
        exact map_smul (Ideal.Quotient.mkₐ (ZMod 2) (Ideal.span ({X ^ n - 1} : Set F[X]))) a
          (X ^ m * U)
      rw [hsm, map_smul]
      have hpow_mod : mkPolyQuot n (X ^ m : F[X]) = mkPolyQuot n (X ^ (m % n)) := by
        rw [mkPolyQuot_eq_iff]
        have hq := Nat.div_add_mod m n
        have hfac : ∀ k : ℕ, (X ^ n - 1 : F[X]) ∣ X ^ (n * k) - 1 := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            rcases ihk with ⟨W, hW⟩
            refine ⟨X ^ (n * k) + W, ?_⟩
            calc
              X ^ (n * (k + 1)) - 1 = X ^ (n * k) * (X ^ n - 1) + (X ^ (n * k) - 1) := by
                rw [mul_add, mul_one]; ring
              _ = (X ^ n - 1) * (X ^ (n * k) + W) := by rw [hW]; ring
        rcases hfac (m / n) with ⟨W, hW⟩
        refine ⟨X ^ (m % n) * W, ?_⟩
        calc
          X ^ m - X ^ (m % n) = X ^ (m % n) * (X ^ (n * (m / n)) - 1) := by
            rw [mul_sub, mul_one, ← pow_add, add_comm (m % n), hq]
          _ = (X ^ n - 1) * (X ^ (m % n) * W) := by rw [hW]; ring
      have h0 : polySympForm 2 F ω n c (mkPolyQuot n (X ^ m) * c') = 0 := by
        rw [hpow_mod]
        exact hbase ⟨m % n, Nat.mod_lt m (Nat.pos_of_ne_zero (NeZero.ne n))⟩
      rw [h0, smul_zero]
  have hshift : ∀ (k : ℕ) (x y : PolyQuot F n),
      polySympForm 2 F ω n (mkPolyQuot n (X ^ k) * x) (mkPolyQuot n (X ^ k) * y) =
        polySympForm 2 F ω n x y := by
    intro k
    induction k with
    | zero => intro _ _; simp [mkPolyQuot_apply]
    | succ k ih =>
      intro a b
      have hstep : ∀ z : PolyQuot F n,
          mkPolyQuot n (X ^ (k + 1)) * z = mkPolyQuot n X * (mkPolyQuot n (X ^ k) * z) := by
        intro z; simp [mkPolyQuot_apply, pow_succ', map_mul, mul_assoc]
      have hsh : ∀ z : PolyQuot F n,
          (TauCeti.cyclicQuotLinearEquiv F n).symm (mkPolyQuot n X * z) =
            TauCeti.cyclicShift F n ((TauCeti.cyclicQuotLinearEquiv F n).symm z) := by
        intro z
        apply (TauCeti.cyclicQuotLinearEquiv F n).injective
        rw [LinearEquiv.apply_symm_apply, TauCeti.cyclicQuotLinearEquiv_cyclicShift,
          LinearEquiv.apply_symm_apply]
        rfl
      rw [hstep, hstep, polySympForm_apply, hsh, hsh,
        symplecticForm_cyclicShift 2 F ω n _ _, ← polySympForm_apply, ih]
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [add_smul, map_add, LinearMap.add_apply]
    rw [ih₁ (Submodule.smul_mem _ _ (Submodule.subset_span rfl)),
      ih₂ (Submodule.smul_mem _ _ (Submodule.subset_span rfl)), add_zero]
  | monomial m a =>
    have hsm : (Polynomial.monomial m a : (ZMod 2)[X]) • c =
        a • (mkPolyQuot n (X ^ m) * c) := by
      obtain ⟨U, hU⟩ := Ideal.Quotient.mk_surjective c
      rw [← Polynomial.C_mul_X_pow_eq_monomial, zmodPoly_smul_def, ← hU, mkPolyQuot_apply,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        ← map_mul, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply (ZMod 2) F F[X], ← Algebra.smul_def, smul_mul_assoc]
      exact map_smul (Ideal.Quotient.mkₐ (ZMod 2) (Ideal.span ({X ^ n - 1} : Set F[X]))) a
        (X ^ m * U)
    rw [hsm, LinearMap.map_smul₂]
    have hdm : n * (m / n) + m % n = m := Nat.div_add_mod m n
    have hdiv : (n - m % n) % n + m = n * (m / n + if m % n = 0 then 0 else 1) := by
      have hpos := Nat.pos_of_ne_zero (NeZero.ne n)
      have hlt := Nat.mod_lt m hpos
      by_cases h0 : m % n = 0
      · simp [h0]; omega
      · rw [Nat.mod_eq_of_lt (by omega), ite_eq_right h0, mul_add, mul_one]; omega
    have h1 : mkPolyQuot n (X ^ (m + (n - m % n) % n) : F[X]) = 1 := by
      rw [add_comm m, hdiv, pow_mul, map_pow]
      have hx1 : mkPolyQuot n (X ^ n : F[X]) = 1 :=
        ((mkPolyQuot_eq_iff (R := F) n (X ^ n) 1).mpr ⟨1, by ring⟩).trans (map_one _)
      rw [hx1, one_pow]
    have hxn_eq : (mkPolyQuot n (X ^ m : F[X])) * (mkPolyQuot n (X ^ ((n - m % n) % n))) *
        (Q • c') = Q • c' := by
      rw [mul_assoc, ← mul_assoc (mkPolyQuot n (X ^ m)), ← map_mul, ← pow_add, h1, one_mul]
    let Q' := (X ^ ((n - m % n) % n) : (ZMod 2)[X]) * Q
    have hQ' : mkPolyQuot n (X ^ m : F[X]) * (Q' • c') = Q • c' := by
      have hsmQ : Q' • c' = mkPolyQuot n (X ^ ((n - m % n) % n)) * (Q • c') := by
        dsimp only [Q']
        rw [mul_smul]
        obtain ⟨U, hU⟩ := Ideal.Quotient.mk_surjective (Q • c')
        rw [← hU, zmodPoly_smul_def]
        simp only [Polynomial.map_pow, Polynomial.map_X, mkPolyQuot_apply, ← map_mul]
      rw [hsmQ, ← mul_assoc]
      exact hxn_eq
    rw [← hQ', hshift, hright Q', smul_zero]

theorem polyNearlySelfOrthogonalParam_eq_zero_of_bool_cert {F : Type*} [Field F]
    [Algebra (ZMod 2) F] {ω : F} [QuadraticBasis 2 F ω] {n : ℕ} [NeZero n]
    {gExps kExps hExps : List ℕ}
    (hchk : checkSelfOrthogonalCert n gExps kExps hExps = true) :
    polyNearlySelfOrthogonalParam (ω := ω)
      (polyTripleCode F ω n
        { g := polyOfExponents gExps, k := polyOfExponents kExps,
          h := polyOfExponents hExps }) =
      0 := by
  have hn0 : n ≠ 0 := NeZero.ne n
  obtain ⟨hh_nil, horth⟩ := checkSelfOrthogonalCert_spec hn0 hchk
  have hh0 : polyOfExponents hExps = 0 := by rw [hh_nil, polyOfExponents_nil]
  have hz : mkPolyQuot n (ofNatPoly (expsToNat gExps)) *
        polyInvQuot n (mkPolyQuot n (ofNatPoly (expsToNat kExps))) =
      mkPolyQuot n (ofNatPoly (expsToNat kExps)) *
        polyInvQuot n (mkPolyQuot n (ofNatPoly (expsToNat gExps))) := by
    have h0 := mkPolyQuot_ofNatPoly_eq_zero_of_checkZeroMod (n := n) horth
    rw [ofNatPoly_xor, ofNatPoly_polyMulNat, ofNatPoly_polyMulNat, map_add, map_mul, map_mul,
      mkPolyQuot_ofNatPoly_polyInvNat, mkPolyQuot_ofNatPoly_polyInvNat] at h0
    have hsub := eq_neg_of_add_eq_zero_left h0
    have hneg : -(mkPolyQuot n (ofNatPoly (expsToNat kExps)) *
          polyInvQuot n (mkPolyQuot n (ofNatPoly (expsToNat gExps)))) =
        mkPolyQuot n (ofNatPoly (expsToNat kExps)) *
          polyInvQuot n (mkPolyQuot n (ofNatPoly (expsToNat gExps))) := by
      have h2 : (2 : PolyQuot (ZMod 2) n) = 0 := by
        rw [← map_ofNat (mkPolyQuot n) 2,
          ← map_ofNat (Polynomial.C : ZMod 2 →+* (ZMod 2)[X]) 2,
          show (2 : ZMod 2) = 0 from rfl, map_zero, map_zero]
      calc
        -(mkPolyQuot n (ofNatPoly (expsToNat kExps)) *
            polyInvQuot n (mkPolyQuot n (ofNatPoly (expsToNat gExps)))) =
          -(mkPolyQuot n (ofNatPoly (expsToNat kExps)) *
              polyInvQuot n (mkPolyQuot n (ofNatPoly (expsToNat gExps)))) +
            2 * (mkPolyQuot n (ofNatPoly (expsToNat kExps)) *
              polyInvQuot n (mkPolyQuot n (ofNatPoly (expsToNat gExps)))) := by
          rw [h2, zero_mul, add_zero]
        _ = _ := by ring
    rwa [hneg] at hsub
  have hself : polyTripleCode F ω n
        { g := polyOfExponents gExps, k := polyOfExponents kExps, h := polyOfExponents hExps } ≤
      polySympDual (ω := ω) (polyTripleCode F ω n
        { g := polyOfExponents gExps, k := polyOfExponents kExps,
          h := polyOfExponents hExps }) := by
    have hiff := (selfOrthogonal_iff_polyInv (p := 2) (F := F) (ω := ω) (n := n)
      (mkPolyQuot n (ofNatPoly (expsToNat gExps)))
      (mkPolyQuot n (ofNatPoly (expsToNat kExps))) 0).mpr ⟨by simp, hz⟩
    simp only [mkPolyQuot_apply, Ideal.Quotient.lift_mk, RingHom.comp_apply,
      Polynomial.coe_mapRingHom, map_zero] at hiff
    simp only [← mkPolyQuot_apply] at hiff
    have heq : polyTripleCode F ω n
        { g := polyOfExponents gExps, k := polyOfExponents kExps, h := polyOfExponents hExps } =
        fpSpan (p := 2)
            (mkPolyQuot n ((ofNatPoly (expsToNat gExps)).map (algebraMap (ZMod 2) F)) +
              mkPolyQuot n (Polynomial.C ω) *
                mkPolyQuot n ((ofNatPoly (expsToNat kExps)).map (algebraMap (ZMod 2) F))) ⊔
          fpSpan (p := 2) (0 : PolyQuot F n) := by
      rw [polyTripleCode_def, hh0, Polynomial.map_zero, mul_zero, ← ofNatPoly_expsToNat,
        ← ofNatPoly_expsToNat, map_add, map_mul, map_zero]
    rwa [heq]
  rw [polyNearlySelfOrthogonalParam_def, inf_of_le_left hself, Nat.sub_self]

theorem finrank_inf_dual_ge_of_bool_cert {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {ω : F} [QuadraticBasis 2 F ω] {n : ℕ} [NeZero n]
    {gExps kExps hExps gpExps kpExps hpExps a1Exps b1Exps a2Exps b2Exps : List ℕ} {dimD : ℕ}
    (hchk : checkSubcodeDualCert n gExps kExps hExps gpExps kpExps hpExps
      a1Exps b1Exps a2Exps b2Exps dimD = true) :
    dimD ≤ Module.finrank (ZMod 2) (submoduleToZModSubmodule
      (polyTripleCode F ω n
          { g := polyOfExponents gExps, k := polyOfExponents kExps,
            h := polyOfExponents hExps } ⊓
        polySympDual (ω := ω) (polyTripleCode F ω n
          { g := polyOfExponents gExps, k := polyOfExponents kExps,
            h := polyOfExponents hExps }))) := by
  have hn0 : n ≠ 0 := NeZero.ne n
  obtain ⟨hdimD, h1, h2, h3, h4, h5, h6, h7⟩ := checkSubcodeDualCert_spec hn0 hchk
  let C := polyTripleCode F ω n
    { g := polyOfExponents gExps, k := polyOfExponents kExps, h := polyOfExponents hExps }
  let D := polyTripleCode F ω n
    { g := polyOfExponents gpExps, k := polyOfExponents kpExps, h := polyOfExponents hpExps }
  have hD_dim : Module.finrank (ZMod 2) (submoduleToZModSubmodule D) = dimD :=
    finrank_polyTripleCode_of_bool_cert hdimD
  have hc1_mem : mkPolyQuot n ((polyOfExponents gpExps).map (algebraMap (ZMod 2) F) +
      Polynomial.C ω * (polyOfExponents kpExps).map (algebraMap (ZMod 2) F)) ∈ C := by
    have hq1 := mkPolyQuot_ofNatPoly_eq_of_checkModEq (n := n) h1
    have hq2 := mkPolyQuot_ofNatPoly_eq_of_checkModEq (n := n) h2
    have hlift1 := congrArg (liftPolyQuot2 F n) hq1
    have hlift2 := congrArg (liftPolyQuot2 F n) hq2
    simp only [ofNatPoly_xor, ofNatPoly_polyMulNat, map_add, map_mul, liftPolyQuot2_mk,
      ofNatPoly_expsToNat] at hlift1 hlift2
    have hgen : mkPolyQuot n ((polyOfExponents gpExps).map (algebraMap (ZMod 2) F) +
          Polynomial.C ω * (polyOfExponents kpExps).map (algebraMap (ZMod 2) F)) =
        polyOfExponents a1Exps • mkPolyQuot n
          ((polyOfExponents gExps).map (algebraMap (ZMod 2) F) +
            Polynomial.C ω * (polyOfExponents kExps).map (algebraMap (ZMod 2) F)) +
        polyOfExponents b1Exps • mkPolyQuot n (Polynomial.C ω *
          (polyOfExponents hExps).map (algebraMap (ZMod 2) F)) := by
      calc
        mkPolyQuot n ((polyOfExponents gpExps).map (algebraMap (ZMod 2) F) +
            Polynomial.C ω * (polyOfExponents kpExps).map (algebraMap (ZMod 2) F)) =
          mkPolyQuot n ((polyOfExponents gpExps).map (algebraMap (ZMod 2) F)) +
            mkPolyQuot n (Polynomial.C ω) *
              mkPolyQuot n ((polyOfExponents kpExps).map (algebraMap (ZMod 2) F)) := by
          simp only [map_add, map_mul]
        _ = _ := by
          rw [← hlift1, ← hlift2]
          simp only [zmodPoly_smul_def, map_add, map_mul]
          ring
    rw [hgen]
    exact C.add_mem (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.subset_span rfl)))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span rfl)))
  have hc2_mem : mkPolyQuot n (Polynomial.C ω *
      (polyOfExponents hpExps).map (algebraMap (ZMod 2) F)) ∈ C := by
    have hq3 := congrArg (liftPolyQuot2 F n)
      (mkPolyQuot_ofNatPoly_eq_zero_of_checkZeroMod (n := n) h3)
    have hq4 := congrArg (liftPolyQuot2 F n) (mkPolyQuot_ofNatPoly_eq_of_checkModEq (n := n) h4)
    simp only [ofNatPoly_xor, ofNatPoly_polyMulNat, map_add, map_mul, map_zero,
      liftPolyQuot2_mk, ofNatPoly_expsToNat] at hq3 hq4
    have hgen : mkPolyQuot n (Polynomial.C ω *
          (polyOfExponents hpExps).map (algebraMap (ZMod 2) F)) =
        polyOfExponents a2Exps • mkPolyQuot n
          ((polyOfExponents gExps).map (algebraMap (ZMod 2) F) +
            Polynomial.C ω * (polyOfExponents kExps).map (algebraMap (ZMod 2) F)) +
        polyOfExponents b2Exps • mkPolyQuot n (Polynomial.C ω *
          (polyOfExponents hExps).map (algebraMap (ZMod 2) F)) := by
      calc
        mkPolyQuot n (Polynomial.C ω * (polyOfExponents hpExps).map (algebraMap (ZMod 2) F)) =
          mkPolyQuot n (Polynomial.C ω) *
            mkPolyQuot n ((polyOfExponents hpExps).map (algebraMap (ZMod 2) F)) := map_mul _ _ _
        _ = _ := by
          rw [← hq4]
          simp only [zmodPoly_smul_def, map_add, map_mul]
          linear_combination -hq3
    rw [hgen]
    exact C.add_mem (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.subset_span rfl)))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span rfl)))
  have hD_le_C : D ≤ C := by
    dsimp only [D]
    rw [polyTripleCode_def]
    exact sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hc1_mem))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hc2_mem))
  have hD_le_dual : D ≤ polySympDual (ω := ω) C := by
    intro y hy
    rw [mem_polySympDual_iff]
    intro x hx
    have h11 := polySympForm_fpSpan_of_eq (F := F) (ω := ω) (n := n)
      (expsToNat gpExps) (expsToNat kpExps) (expsToNat gExps) (expsToNat kExps) (by
        have hz := mkPolyQuot_ofNatPoly_eq_zero_of_checkZeroMod (n := n) h5
        rw [ofNatPoly_xor, ofNatPoly_polyMulNat, ofNatPoly_polyMulNat, map_add, map_mul,
          map_mul, mkPolyQuot_ofNatPoly_polyInvNat, mkPolyQuot_ofNatPoly_polyInvNat] at hz
        have hneg : -(mkPolyQuot n (ofNatPoly (expsToNat gpExps)) *
              polyInvQuot n (mkPolyQuot n (ofNatPoly (expsToNat kExps)))) =
            mkPolyQuot n (ofNatPoly (expsToNat gpExps)) *
              polyInvQuot n (mkPolyQuot n (ofNatPoly (expsToNat kExps))) := by
          have h2' : (2 : PolyQuot (ZMod 2) n) = 0 := by
            rw [← map_ofNat (mkPolyQuot n) 2,
              ← map_ofNat (Polynomial.C : ZMod 2 →+* (ZMod 2)[X]) 2,
              show (2 : ZMod 2) = 0 from rfl, map_zero, map_zero]
          calc
            -(mkPolyQuot n (ofNatPoly (expsToNat gpExps)) *
                polyInvQuot n (mkPolyQuot n (ofNatPoly (expsToNat kExps)))) =
              -(mkPolyQuot n (ofNatPoly (expsToNat gpExps)) *
                  polyInvQuot n (mkPolyQuot n (ofNatPoly (expsToNat kExps)))) +
                2 * (mkPolyQuot n (ofNatPoly (expsToNat gpExps)) *
                  polyInvQuot n (mkPolyQuot n (ofNatPoly (expsToNat kExps)))) := by
              rw [h2', zero_mul, add_zero]
            _ = _ := by ring
        rwa [sub_eq_add_neg, hneg])
    have h12 := polySympForm_fpSpan_of_eq (F := F) (ω := ω) (n := n)
      (expsToNat gpExps) (expsToNat kpExps) 0 (expsToNat hExps) (by
        have hz := mkPolyQuot_ofNatPoly_eq_zero_of_checkZeroMod (n := n) h6
        rw [ofNatPoly_polyMulNat, map_mul, mkPolyQuot_ofNatPoly_polyInvNat] at hz
        rw [ofNatPoly_zero, map_zero, map_zero, mul_zero, zero_sub, neg_eq_zero, hz])
    have h21 := polySympForm_fpSpan_of_eq (F := F) (ω := ω) (n := n)
      0 (expsToNat hpExps) (expsToNat gExps) (expsToNat kExps) (by
        have hz := mkPolyQuot_ofNatPoly_eq_zero_of_checkZeroMod (n := n) h7
        rw [ofNatPoly_polyMulNat, map_mul, mkPolyQuot_ofNatPoly_polyInvNat] at hz
        rw [ofNatPoly_zero, map_zero, zero_mul, sub_zero, hz])
    have h22 := polySympForm_fpSpan_of_eq (F := F) (ω := ω) (n := n)
      0 (expsToNat hpExps) 0 (expsToNat hExps) (by
        rw [ofNatPoly_zero, map_zero, map_zero, mul_zero, zero_mul, sub_zero])
    have hy_sup : y ∈ fpSpan (p := 2)
          (liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly (expsToNat gpExps))) +
            mkPolyQuot n (Polynomial.C ω) *
              liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly (expsToNat kpExps)))) ⊔
        fpSpan (p := 2) (liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly 0)) +
          mkPolyQuot n (Polynomial.C ω) *
            liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly (expsToNat hpExps)))) := by
      simp only [liftPolyQuot2_mk, ofNatPoly_zero, ofNatPoly_expsToNat, map_zero, zero_add,
        ← map_mul, ← map_add]
      dsimp only [D] at hy
      rwa [polyTripleCode_def] at hy
    have hx_sup : x ∈ fpSpan (p := 2)
          (liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly (expsToNat gExps))) +
            mkPolyQuot n (Polynomial.C ω) *
              liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly (expsToNat kExps)))) ⊔
        fpSpan (p := 2) (liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly 0)) +
          mkPolyQuot n (Polynomial.C ω) *
            liftPolyQuot2 F n (mkPolyQuot n (ofNatPoly (expsToNat hExps)))) := by
      simp only [liftPolyQuot2_mk, ofNatPoly_zero, ofNatPoly_expsToNat, map_zero, zero_add,
        ← map_mul, ← map_add]
      dsimp only [C] at hx
      rwa [polyTripleCode_def] at hx
    rcases Submodule.mem_sup.mp hy_sup with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rcases Submodule.mem_sup.mp hx_sup with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    have hflip : ∀ u v : PolyQuot F n,
        polySympForm 2 F ω n u v = -polySympForm 2 F ω n v u := by
      intro u v
      rw [polySympForm_apply, symplecticForm_neg_symm, ← polySympForm_apply]
    simp only [map_add, LinearMap.add_apply]
    rw [hflip x₁ y₁, h11 y₁ hy₁ x₁ hx₁, neg_zero,
      hflip x₂ y₁, h12 y₁ hy₁ x₂ hx₂, neg_zero,
      hflip x₁ y₂, h21 y₂ hy₂ x₁ hx₁, neg_zero,
      hflip x₂ y₂, h22 y₂ hy₂ x₂ hx₂, neg_zero, add_zero, zero_add]
  have hle_zmod : submoduleToZModSubmodule D ≤
      submoduleToZModSubmodule (C ⊓ polySympDual (ω := ω) C) :=
    fun z hz ↦ ⟨hD_le_C hz, hD_le_dual hz⟩
  let _ : FiniteDimensional (ZMod 2) F := finiteDimensional_of_quadraticBasis 2 F ω
  let _ : FiniteDimensional (ZMod 2) (PolyQuot F n) :=
    ((TauCeti.cyclicQuotLinearEquiv F n).restrictScalars (ZMod 2)).finiteDimensional
  rw [← hD_dim]
  exact Submodule.finrank_mono hle_zmod

private theorem coeff_zero_cyclicQuot_symm {n : ℕ} [NeZero n] (P : (ZMod 2)[X])
    (hdeg : P.natDegree < n) :
    ((TauCeti.cyclicQuotLinearEquiv (ZMod 2) n).symm (mkPolyQuot n P)) 0 = P.coeff 0 := by
  let w : Fin n → ZMod 2 := fun j ↦ P.coeff j.1
  have hcw : TauCeti.codewordToPoly w = P := by
    ext m
    by_cases hm : m < n
    · rw [TauCeti.coeff_codewordToPoly w ⟨m, hm⟩]
    · rw [TauCeti.coeff_codewordToPoly_of_ge w (Nat.not_lt.mp hm)]
      by_cases hP0 : P = 0
      · simp [hP0]
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have heq : (TauCeti.cyclicQuotLinearEquiv (ZMod 2) n).symm (mkPolyQuot n P) = w := by
    apply (TauCeti.cyclicQuotLinearEquiv (ZMod 2) n).injective
    rw [LinearEquiv.apply_symm_apply, TauCeti.cyclicQuotLinearEquiv_apply, hcw]
    rfl
  rw [heq]
  rfl

theorem polyNearlySelfOrthogonalParam_ge_of_bool_cert {F : Type*} [Field F]
    [Algebra (ZMod 2) F] {ω : F} [QuadraticBasis 2 F ω] {n : ℕ} [NeZero n]
    {gExps kExps hExps : List ℕ} {pairs : List (List ℕ × List ℕ)}
    (hchk : checkHyperbolicPairs n gExps kExps hExps pairs = true) :
    pairs.length ≤ polyNearlySelfOrthogonalParam (ω := ω)
      (polyTripleCode F ω n
        { g := polyOfExponents gExps, k := polyOfExponents kExps,
          h := polyOfExponents hExps }) := by
  have hn0 : n ≠ 0 := NeZero.ne n
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  obtain ⟨hlen_even, hchk⟩ := checkHyperbolicPairs_spec hn0 hchk
  let C := polyTripleCode F ω n
    { g := polyOfExponents gExps, k := polyOfExponents kExps, h := polyOfExponents hExps }
  let g := expsToNat gExps
  let k := expsToNat kExps
  let h := expsToNat hExps
  let xn := expsToNat [0, n]
  let vec : Fin pairs.length → PolyQuot F n := fun i ↦
    let p := pairs[i.1]
    polyOfExponents p.1 • mkPolyQuot n ((polyOfExponents gExps).map (algebraMap (ZMod 2) F) +
        Polynomial.C ω * (polyOfExponents kExps).map (algebraMap (ZMod 2) F)) +
      polyOfExponents p.2 • mkPolyQuot n (Polynomial.C ω *
        (polyOfExponents hExps).map (algebraMap (ZMod 2) F))
  have hvec_mem : ∀ i, vec i ∈ C := by
    intro i
    exact C.add_mem (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.subset_span rfl)))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span rfl)))
  have hdot : ∀ i j : Fin pairs.length,
      polySympForm 2 F ω n (vec i) (vec j) =
        if (i.1 / 2 = j.1 / 2 ∧ i.1 ≠ j.1) then (1 : ZMod 2) else 0 := by
    intro i j
    have hhi := hchk i j
    obtain ⟨hprod1, hprod2, hr_val⟩ := sympPairDot_spec hhi
    let u₁ := expsToNat pairs[i.1].1
    let v₁ := expsToNat pairs[i.1].2
    let u₂ := expsToNat pairs[j.1].1
    let v₂ := expsToNat pairs[j.1].2
    let p₁ := polyMulNat u₁ g
    let q₁ := polyMulNat u₁ k ^^^ polyMulNat v₁ h
    let p₂ := polyMulNat u₂ g
    let q₂ := polyMulNat u₂ k ^^^ polyMulNat v₂ h
    have hv_eq : ∀ (x : Fin pairs.length), vec x =
        mkPolyQuot n ((ofNatPoly (polyMulNat (expsToNat pairs[x.1].1) g)).map
          (algebraMap (ZMod 2) F)) +
        mkPolyQuot n (Polynomial.C ω) *
          mkPolyQuot n ((ofNatPoly (polyMulNat (expsToNat pairs[x.1].1) k ^^^
            polyMulNat (expsToNat pairs[x.1].2) h)).map (algebraMap (ZMod 2) F)) := by
      intro x
      simp only [vec, g, k, h, zmodPoly_smul_def, ofNatPoly_xor, ofNatPoly_polyMulNat,
        ofNatPoly_expsToNat, Polynomial.map_add, Polynomial.map_mul, map_add, map_mul]
      ring
    rw [hv_eq i, hv_eq j]
    have hform := polySympForm_mul_X_pow_eq_coeff (F := F) (ω := ω) (n := n)
      (mkPolyQuot n (ofNatPoly p₁)) (mkPolyQuot n (ofNatPoly q₁))
      (mkPolyQuot n (ofNatPoly p₂)) (mkPolyQuot n (ofNatPoly q₂)) 0
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, map_one, one_mul,
      mkPolyQuot_apply, Ideal.Quotient.lift_mk, RingHom.comp_apply,
      Polynomial.coe_mapRingHom] at hform
    simp only [← mkPolyQuot_apply] at hform
    rw [hform]
    set qr := polyDivModNat (polyMulNat q₁ (polyInvNat n p₂) ^^^
      polyMulNat p₁ (polyInvNat n q₂)) xn
    have heq_prod : ofNatPoly qr.1 * (X ^ n - 1) + ofNatPoly qr.2 =
        ofNatPoly q₁ * ofNatPoly (polyInvNat n p₂) +
          ofNatPoly p₁ * ofNatPoly (polyInvNat n q₂) := by
      have heq' := congrArg ofNatPoly (beq_iff_eq.mp hprod1)
      simpa [q₁, q₂, p₁, p₂, u₁, v₁, u₂, v₂, g, k, h, xn, ofNatPoly_xor,
        ofNatPoly_polyMulNat, xn_ofNatPoly_eq] using heq'
    have hquot_prod :
        mkPolyQuot n (ofNatPoly q₁) * polyInvQuot n (mkPolyQuot n (ofNatPoly p₂)) -
          mkPolyQuot n (ofNatPoly p₁) * polyInvQuot n (mkPolyQuot n (ofNatPoly q₂)) =
        mkPolyQuot n (ofNatPoly qr.2) := by
      have hneg : -(mkPolyQuot n (ofNatPoly p₁) * polyInvQuot n (mkPolyQuot n (ofNatPoly q₂))) =
          mkPolyQuot n (ofNatPoly p₁) * polyInvQuot n (mkPolyQuot n (ofNatPoly q₂)) := by
        have h2 : (2 : PolyQuot (ZMod 2) n) = 0 := by
          rw [← map_ofNat (mkPolyQuot n) 2,
            ← map_ofNat (Polynomial.C : ZMod 2 →+* (ZMod 2)[X]) 2,
            show (2 : ZMod 2) = 0 from rfl, map_zero, map_zero]
        calc
          -(mkPolyQuot n (ofNatPoly p₁) * polyInvQuot n (mkPolyQuot n (ofNatPoly q₂))) =
            -(mkPolyQuot n (ofNatPoly p₁) * polyInvQuot n (mkPolyQuot n (ofNatPoly q₂))) +
              2 * (mkPolyQuot n (ofNatPoly p₁) *
                polyInvQuot n (mkPolyQuot n (ofNatPoly q₂))) := by
            rw [h2, zero_mul, add_zero]
          _ = _ := by ring
      rw [sub_eq_add_neg, hneg, ← mkPolyQuot_ofNatPoly_polyInvNat,
        ← mkPolyQuot_ofNatPoly_polyInvNat, ← map_mul, ← map_mul, ← map_add, ← heq_prod,
        mkPolyQuot_eq_iff]
      exact ⟨ofNatPoly qr.1, by ring⟩
    rw [hquot_prod]
    have hdeg_r : (ofNatPoly qr.2).natDegree < n := by
      by_cases h0 : qr.2 = 0
      · rw [h0, ofNatPoly_zero, Polynomial.natDegree_zero]
        exact hn_pos
      · rw [natDegree_ofNatPoly h0]
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hprod2
        exact hprod2.resolve_left h0
    rw [coeff_zero_cyclicQuot_symm _ hdeg_r, coeff_ofNatPoly]
    have hc0 : (if qr.2.testBit 0 then (1 : ZMod 2) else 0) = boolToZMod2 (qr.2 % 2 == 1) := by
      rw [Nat.testBit_zero]
      by_cases hmod : qr.2 % 2 = 1
      · simp [hmod]
      · simp [hmod, beq_false_of_ne hmod]
    rw [hc0, hr_val]
    by_cases hcond : i.1 / 2 = j.1 / 2 ∧ i.1 ≠ j.1
    · have hb : ((i.1 / 2 == j.1 / 2) && (i.1 != j.1)) = true := by
        simp [hcond]
      rw [hb, ite_eq_left hcond]
      rfl
    · have hb : ((i.1 / 2 == j.1 / 2) && (i.1 != j.1)) = false := by
        by_cases hdiv : i.1 / 2 = j.1 / 2
        · have hne : i.1 = j.1 := Classical.byContradiction fun hc ↦ hcond ⟨hdiv, hc⟩
          simp [hne]
        · simp [hdiv]
      rw [hb, ite_eq_right hcond]
      rfl
  let partner (i : Fin pairs.length) : Fin pairs.length :=
    ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, by have := i.2; split_ifs <;> omega⟩
  have hpartner_dot : ∀ i j : Fin pairs.length,
      polySympForm 2 F ω n (vec (partner i)) (vec j) = if j = i then (1 : ZMod 2) else 0 := by
    intro i j
    rw [hdot (partner i) j]
    have hiff : ((partner i).1 / 2 = j.1 / 2 ∧ (partner i).1 ≠ j.1) ↔ j = i := by
      constructor
      · rintro ⟨hdiv, hne⟩
        ext
        dsimp only [partner] at hdiv hne
        split_ifs at hdiv hne <;> omega
      · rintro rfl
        dsimp only [partner]
        split_ifs <;> omega
    by_cases h1 : (partner i).1 / 2 = j.1 / 2 ∧ (partner i).1 ≠ j.1
    · have h2 : j = i := hiff.mp h1
      rw [ite_eq_left h1, ite_eq_left h2]
    · have h2 : j ≠ i := fun hc ↦ h1 (hiff.mpr hc)
      rw [ite_eq_right h1, ite_eq_right h2]
  let L : (Fin pairs.length → ZMod 2) →ₗ[ZMod 2] PolyQuot F n :=
    Fintype.linearCombination (ZMod 2) vec
  have hL_dot : ∀ (i : Fin pairs.length) (c : Fin pairs.length → ZMod 2),
      polySympForm 2 F ω n (vec (partner i)) (L c) = c i := by
    intro i c
    simp only [L, Fintype.linearCombination_apply, map_sum, LinearMap.map_smul, smul_eq_mul,
      hpartner_dot]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    ext i
    have h0 := hL_dot i c
    rw [hc, map_zero] at h0
    exact h0.symm
  let W : Submodule (ZMod 2) (PolyQuot F n) := LinearMap.range L
  have hW_dim : Module.finrank (ZMod 2) W = pairs.length := by
    have hfin := (LinearEquiv.ofInjective L hL_inj).finrank_eq
    simpa [W, Module.finrank_fin_fun] using hfin.symm
  have hW_le : W ≤ submoduleToZModSubmodule C := by
    rintro _ ⟨c, rfl⟩
    change L c ∈ C
    simp only [L, Fintype.linearCombination_apply]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hsm : c i • vec i = (Polynomial.C (c i) : (ZMod 2)[X]) • vec i := by
      rw [zmodPoly_smul_def, Polynomial.map_C, Algebra.smul_def]; rfl
    rw [hsm]
    exact C.smul_mem _ (hvec_mem i)
  have hdisj : Disjoint W (submoduleToZModSubmodule (C ⊓ polySympDual (ω := ω) C)) := by
    rw [Submodule.disjoint_def]
    rintro x ⟨c, rfl⟩ ⟨_, hxdual⟩
    have hc0 : c = 0 := by
      ext i
      have h0 := (mem_polySympDual_iff.mp hxdual) (vec (partner i)) (hvec_mem (partner i))
      rw [hL_dot i c] at h0
      exact h0
    simp [hc0]
  have hle_sup : W ⊔ submoduleToZModSubmodule (C ⊓ polySympDual (ω := ω) C) ≤
      submoduleToZModSubmodule C :=
    sup_le hW_le (fun _ h ↦ h.1)
  let _ : FiniteDimensional (ZMod 2) F := finiteDimensional_of_quadraticBasis 2 F ω
  let _ : FiniteDimensional (ZMod 2) (PolyQuot F n) :=
    ((TauCeti.cyclicQuotLinearEquiv F n).restrictScalars (ZMod 2)).finiteDimensional
  have hsum_le := Submodule.finrank_mono hle_sup
  have hfin_sup := Submodule.finrank_sup_add_finrank_inf_eq W
    (submoduleToZModSubmodule (C ⊓ polySympDual (ω := ω) C))
  rw [hdisj.eq_bot, finrank_bot, add_zero, hW_dim] at hfin_sup
  dsimp only [C] at hfin_sup hsum_le
  rw [polyNearlySelfOrthogonalParam_def]
  omega

theorem finrank_map_cyclicQuotSymm {p n : ℕ} [Fact p.Prime] [NeZero n] {F : Type*} [Field F]
    [Algebra (ZMod p) F] (C : Submodule (ZMod p)[X] (PolyQuot F n)) :
    Module.finrank (ZMod p) ↥((submoduleToZModSubmodule C).map
      ((TauCeti.cyclicQuotLinearEquiv F n).symm.restrictScalars (ZMod p)).toLinearMap) =
      Module.finrank (ZMod p) (submoduleToZModSubmodule C) :=
  (Submodule.equivMapOfInjective _
    ((TauCeti.cyclicQuotLinearEquiv F n).symm.restrictScalars (ZMod p)).injective
    (submoduleToZModSubmodule C)).symm.finrank_eq

theorem nearlySelfOrthogonalParam_map_cyclicQuotSymm {p n : ℕ} [Fact p.Prime] [NeZero n]
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) :
    nearlySelfOrthogonalParam p F ω n ((submoduleToZModSubmodule C).map
      ((TauCeti.cyclicQuotLinearEquiv F n).symm.restrictScalars (ZMod p)).toLinearMap) =
      polyNearlySelfOrthogonalParam (ω := ω) C := by
  let e : PolyQuot F n ≃ₗ[ZMod p] (Fin n → F) :=
    (TauCeti.cyclicQuotLinearEquiv F n).symm.restrictScalars (ZMod p)
  have hdual := polySympDual_eq_map_symplecticDual (ω := ω) C
  have he_symm : ∀ S : Submodule (ZMod p) (Fin n → F),
      (S.map ((TauCeti.cyclicQuotLinearEquiv F n).restrictScalars (ZMod p)).toLinearMap).map
        e.toLinearMap = S := by
    intro S
    ext x
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply, e]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, hxy⟩
      rw [← hxy, LinearEquiv.symm_apply_apply]
      exact hz
    · intro hx
      exact ⟨(TauCeti.cyclicQuotLinearEquiv F n) x, ⟨x, hx, rfl⟩,
        (TauCeti.cyclicQuotLinearEquiv F n).symm_apply_apply x⟩
  have hdual_map : (submoduleToZModSubmodule (polySympDual (ω := ω) C)).map e.toLinearMap =
      symplecticDual p F ω n ((submoduleToZModSubmodule C).map e.toLinearMap) := by
    rw [hdual]
    exact he_symm _
  have hinf_map : (submoduleToZModSubmodule (C ⊓ polySympDual (ω := ω) C)).map e.toLinearMap =
      (submoduleToZModSubmodule C).map e.toLinearMap ⊓
        symplecticDual p F ω n ((submoduleToZModSubmodule C).map e.toLinearMap) := by
    rw [← hdual_map]
    have hinf_sub : submoduleToZModSubmodule (C ⊓ polySympDual (ω := ω) C) =
        submoduleToZModSubmodule C ⊓ submoduleToZModSubmodule (polySympDual (ω := ω) C) := by rfl
    rw [hinf_sub, Submodule.map_inf _ e.injective]
  have hfin1 := (Submodule.equivMapOfInjective _ e.injective
    (submoduleToZModSubmodule C)).symm.finrank_eq
  have hfin2 := (Submodule.equivMapOfInjective _ e.injective
    (submoduleToZModSubmodule (C ⊓ polySympDual (ω := ω) C))).symm.finrank_eq
  have he_def :
      nearlySelfOrthogonalParam p F ω n ((submoduleToZModSubmodule C).map e.toLinearMap) =
        Module.finrank (ZMod p) ↥((submoduleToZModSubmodule C).map e.toLinearMap) -
          Module.finrank (ZMod p) ↥((submoduleToZModSubmodule C).map e.toLinearMap ⊓
            symplecticDual p F ω n ((submoduleToZModSubmodule C).map e.toLinearMap)) := by
        rfl
  change nearlySelfOrthogonalParam p F ω n ((submoduleToZModSubmodule C).map e.toLinearMap) = _
  rw [he_def, polyNearlySelfOrthogonalParam_def, ← hinf_map, hfin1, hfin2]

end SymplecticCertProofs

end Papers.arxiv_2301_00753
