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

public import Papers.arxiv_2301_00753.ReciprocalFactor

/-!
# Componentwise Symplectic Duals and Dual Generator Triple (Lemmas 4.3–4.4, Theorem 4.5)

Formalization of Section 4 Lemmas 4.3–4.4 and Theorem 4.5 of Dastbasteh and Shivji
(`arXiv:2301.00753v1`):

1. **Lemma 4.3 (`polySympDual_componentSubmodule`)**:
   For each monic irreducible factor `f ∈ irredFactors p n`, the symplectic dual of `N_f` is the
   direct sum `⨁_{g ≠ f*} N_g`.
2. **Lemma 4.4 (`polySympDual_canonicalIrredSubcode`)**:
   For each proper nonzero additive cyclic subcode `M = canonicalIrredSubcode f idx < N_f`, its
   symplectic dual is `(⨁_{g ≠ f*} N_g) ⊕ canonicalIrredSubcode f* (dualIrredSubcodeIndex idx)`.
3. **Theorem 4.5 (`dualGenTriple`, `polySympDual_eq_polyTripleCode`)**:
   Explicit generator triple `(g*, k*, h*)` of `polySympDual C` for any additive cyclic code
   `C ≤ PolyQuot F n`.

## Formalization Notes

- **Theorem 4.5 (`AdditiveCyclicCodes_Dastbasteh-Shivji.tex`, line 503)**: The third bullet of
  Theorem 4.5 writes `t_i(x) ≡ s_j(x^{-1}) (mod f_j(x))`, whereas the dual component `i` carries
  modulus `f_i(x)` as stated in line 492 immediately preceding Theorem 4.5 (`t(x) ≡ s(x^{-1})
  (mod f_j(x))` when dualizing into `N_j`). `dualIrredSubcodeIndex` and `dualComponentGenTriple`
  faithfully reduce modulo the target factor `f_i(x)` (matching line 492 and Lemma 4.4); for
  `p = 2, n = 7`, `f = X^3 + X + 1`, `f* = X^3 + X^2 + 1`, and `s(X) = X`, we have
  `X^6 %ₘ f* = X^2 + X ≠ X^2 + 1 = X^6 %ₘ f`.
-/

public section

open Finset Polynomial Submodule

namespace Papers.arxiv_2301_00753

attribute [local instance] zmodPolyModulePolyQuot

private theorem mem_fpSpan_iff₄ {p n : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {x y : PolyQuot F n} :
    y ∈ fpSpan (p := p) x ↔ ∃ Q : (ZMod p)[X], Q • x = y :=
  Submodule.mem_span_singleton

private theorem polyQuot_eq_zero_iff_dvd₄ {R : Type*} [CommRing R] (n : ℕ) (P : R[X]) :
    mkPolyQuot n P = 0 ↔ (X ^ n - 1 : R[X]) ∣ P := by
  change Ideal.Quotient.mk _ P = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

private theorem mkPolyQuot_X_pow_self₄ {R : Type*} [CommRing R] (n : ℕ) :
    mkPolyQuot (R := R) n (X ^ n) = 1 :=
  ((mkPolyQuot_eq_iff (R := R) n (X ^ n) 1).mpr ⟨1, by ring⟩).trans (map_one _)

/-! ### Componentwise Symplectic Duals (Lemmas 4.3 & 4.4 and Theorem 4.5) -/

section SymplecticDualStructure

private noncomputable def liftPolyQuot {p n : ℕ} [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] : PolyQuot (ZMod p) n →+* PolyQuot F n :=
  Ideal.Quotient.lift (Ideal.span {X ^ n - 1})
    ((Ideal.Quotient.mk (Ideal.span {X ^ n - 1})).comp
      (Polynomial.mapRingHom (algebraMap (ZMod p) F))) (by
      intro P hP
      rw [Ideal.mem_span_singleton] at hP
      rcases hP with ⟨Q, rfl⟩
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_mul,
        Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))

private theorem liftPolyQuot_mk {p n : ℕ} [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (P : (ZMod p)[X]) :
    liftPolyQuot F (mkPolyQuot n P) =
      mkPolyQuot n (P.map (algebraMap (ZMod p) F)) := by rfl

private theorem polySympForm_shift_eq {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω] {n : ℕ} [NeZero n]
    (k : ℕ) (x y : PolyQuot F n) :
    polySympForm p F ω n (mkPolyQuot n (X ^ k) * x) (mkPolyQuot n (X ^ k) * y) =
      polySympForm p F ω n x y := by
  induction k with
  | zero => simp [mkPolyQuot_apply]
  | succ k ih =>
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
      symplecticForm_cyclicShift p F ω n _ _, ← polySympForm_apply, ih]

private theorem polySympForm_fpSpan_eq_zero_of_mul_polyInvQuot_eq_zero {p : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    {n : ℕ} [NeZero n] (g₁ g₂ g₁' g₂' : PolyQuot (ZMod p) n)
    (horth : g₂ * polyInvQuot n g₁' - g₁ * polyInvQuot n g₂' = 0) :
    let c := liftPolyQuot F g₁ + mkPolyQuot n (Polynomial.C ω) * liftPolyQuot F g₂
    let c' := liftPolyQuot F g₁' + mkPolyQuot n (Polynomial.C ω) * liftPolyQuot F g₂'
    ∀ x ∈ fpSpan (p := p) c, ∀ y ∈ fpSpan (p := p) c',
      polySympForm p F ω n x y = 0 := by
  intro c c' x hx y hy
  rcases mem_fpSpan_iff₄.mp hx with ⟨P, rfl⟩
  rcases mem_fpSpan_iff₄.mp hy with ⟨Q, rfl⟩
  clear hx hy
  have hbase : ∀ i : Fin n, polySympForm p F ω n c (mkPolyQuot n (X ^ (i : ℕ)) * c') = 0 := by
    intro i
    exact (polySympForm_mul_X_pow_eq_coeff g₁ g₂ g₁' g₂' i).trans
      (by rw [horth, map_zero, Pi.zero_apply])
  have hmon_smul : ∀ (m : ℕ) (a : ZMod p) (z : PolyQuot F n),
      (Polynomial.monomial m a : (ZMod p)[X]) • z = a • (mkPolyQuot n (X ^ m) * z) := by
    intro m a z
    obtain ⟨R, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← Polynomial.C_mul_X_pow_eq_monomial, zmodPoly_smul_def, mkPolyQuot_apply,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      ← map_mul, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply (ZMod p) F F[X], ← Algebra.smul_def, smul_mul_assoc]
    exact map_smul
      (Ideal.Quotient.mkₐ (ZMod p) (Ideal.span ({X ^ n - 1} : Set F[X]))) a (X ^ m * R)
  have hmk_X_mod : ∀ m : ℕ, mkPolyQuot n (X ^ m : F[X]) = mkPolyQuot n (X ^ (m % n)) := by
    intro m
    conv_lhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, map_mul, map_pow,
      mkPolyQuot_X_pow_self₄, one_pow, one_mul]
  have hc_orth_Q : ∀ R : (ZMod p)[X], polySympForm p F ω n c (R • c') = 0 := by
    intro R
    induction R using Polynomial.induction_on' with
    | add R₁ R₂ ih₁ ih₂ =>
      rw [add_smul, map_add (polySympForm p F ω n c), ih₁, ih₂, add_zero]
    | monomial m a =>
      rw [hmon_smul, map_smul, hmk_X_mod m,
        hbase ⟨m % n, Nat.mod_lt m (NeZero.pos n)⟩, smul_zero]
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [add_smul, map_add (polySympForm p F ω n), LinearMap.add_apply, ih₁, ih₂, add_zero]
  | monomial m a =>
    have hsmul_left : polySympForm p F ω n (a • (mkPolyQuot n (X ^ m) * c)) (Q • c') =
        a * polySympForm p F ω n (mkPolyQuot n (X ^ m) * c) (Q • c') := by
      rw [map_smul (polySympForm p F ω n), LinearMap.smul_apply, smul_eq_mul]
    rw [hmon_smul, hsmul_left, hmk_X_mod m]
    have hinv_shift : polySympForm p F ω n (mkPolyQuot n (X ^ (m % n)) * c) (Q • c') =
        polySympForm p F ω n c (mkPolyQuot n (X ^ ((n - m % n) % n)) * (Q • c')) := by
      have h1 : mkPolyQuot n (X ^ ((n - m % n) % n)) *
          (mkPolyQuot n (X ^ (m % n)) * c) = c := by
        rw [← mul_assoc, ← map_mul, ← pow_add]
        have hexp : ((n - m % n) % n + m % n) % n = 0 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hn_pos : 0 < n := NeZero.pos n
          have hm_lt : m % n < n := Nat.mod_lt m hn_pos
          have hsum : n - m % n + m % n = n := by omega
          rw [hsum, Nat.mod_self]
        conv_lhs => rw [← Nat.div_add_mod ((n - m % n) % n + m % n) n, pow_add,
          pow_mul, map_mul, map_pow, mkPolyQuot_X_pow_self₄, one_pow, one_mul, hexp,
          pow_zero, map_one, one_mul]
      rw [← polySympForm_shift_eq ((n - m % n) % n) (mkPolyQuot n (X ^ (m % n)) * c) (Q • c'), h1]
    have hmul_Q : mkPolyQuot n (X ^ ((n - m % n) % n)) * (Q • c') =
        (Polynomial.X ^ ((n - m % n) % n) * Q) • c' := by
      simp only [zmodPoly_smul_def, mkPolyQuot_apply, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, map_mul, mul_assoc]
    rw [hinv_shift, hmul_Q, hc_orth_Q, mul_zero]

private theorem iSupIndep_zmod_componentSubmodule {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) (F : Type*) [Field F] [Algebra (ZMod p) F] :
    iSupIndep fun g : irredFactors p n ↦
      submoduleToZModSubmodule (componentSubmodule p F n g.1) := by
  have hint := (iSupIndep_component_inf hcop F ⊤).1
  rw [iSupIndep_def] at hint ⊢
  intro i
  rw [disjoint_iff]
  ext x
  have h0 := Submodule.ext_iff.mp (disjoint_iff.mp (hint i)) x
  simp only [Submodule.mem_inf, top_inf_eq, Submodule.mem_bot,
    mem_submoduleToZModSubmodule] at h0 ⊢
  refine ⟨fun ⟨hxi, hxsup⟩ ↦ h0.mp ⟨hxi, ?_⟩,
    fun hx ↦ by subst hx; exact ⟨zero_mem _, zero_mem _⟩⟩
  have hle : (⨆ (j : irredFactors p n) (_ : j ≠ i),
        submoduleToZModSubmodule (componentSubmodule p F n j.1)) ≤
      submoduleToZModSubmodule
        (⨆ (j : irredFactors p n) (_ : j ≠ i), componentSubmodule p F n j.1) :=
    iSup_le fun j ↦ iSup_le fun hji y hy ↦
      Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hji hy)
  exact hle hxsup

/-- **Lemma 4.3**:
For each irreducible factor `f ∈ irredFactors p n`, the symplectic dual of the minimal two-sided
component `N_f = componentSubmodule p F n f` is the direct sum of `N_g` over all
`g ∈ irredFactors p n` with `g ≠ recipIrredFactor f`. -/
theorem polySympDual_componentSubmodule {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n) :
    polySympDual (ω := ω) (componentSubmodule p F n f) =
      ⨆ g ∈ (irredFactors p n).filter (· ≠ recipIrredFactor f),
        componentSubmodule p F n g := by
  let _ : FiniteDimensional (ZMod p) F := finiteDimensional_of_quadraticBasis p F ω
  let _ : FiniteDimensional (ZMod p) (PolyQuot F n) :=
    ((TauCeti.cyclicQuotLinearEquiv F n).restrictScalars (ZMod p)).finiteDimensional
  have hn0 : n ≠ 0 := NeZero.ne n
  have hfstar : recipIrredFactor f ∈ irredFactors p n :=
    recipIrredFactor_mem_irredFactors hcop hf
  let rhs : Submodule (ZMod p)[X] (PolyQuot F n) :=
    ⨆ g ∈ (irredFactors p n).filter (· ≠ recipIrredFactor f), componentSubmodule p F n g
  have hle : rhs ≤ polySympDual (ω := ω) (componentSubmodule p F n f) := by
    refine iSup₂_le fun g hg ↦ ?_
    rw [Finset.mem_filter] at hg
    rw [componentSubmodule_eq_sup_fpSpan (ω := ω) hcop hg.1,
      componentSubmodule_eq_sup_fpSpan (ω := ω) hcop hf]
    have hprod_zero : mkPolyQuot n (cofactor n f) *
        polyInvQuot n (mkPolyQuot n (cofactor n g)) = 0 := by
      have hgstar : recipIrredFactor g ∈ irredFactors p n :=
        recipIrredFactor_mem_irredFactors hcop hg.1
      have hf_ne_gstar : f ≠ recipIrredFactor g := by
        intro hfeq
        apply hg.2
        rw [hfeq, recipIrredFactor_involutive_of_mem hcop hg.1]
      obtain ⟨u, hu⟩ := mkPolyQuot_cofactor_recipIrredFactor hcop hg.1
      have hu_inv : polyInvQuot n (mkPolyQuot n (cofactor n g)) =
          (u⁻¹ : (PolyQuot (ZMod p) n)ˣ) * mkPolyQuot n (cofactor n (recipIrredFactor g)) := by
        rw [hu, ← mul_assoc, Units.inv_mul, one_mul]
      rw [hu_inv]
      have hdvd_cof : f ∣ cofactor n (recipIrredFactor g) := by
        have hcop_fg : IsCoprime f (recipIrredFactor g) :=
          pairwise_isCoprime_irredFactors hf hgstar hf_ne_gstar
        have hdvd_prod : f ∣ recipIrredFactor g * cofactor n (recipIrredFactor g) := by
          rw [mul_cofactor_eq hcop hgstar]
          exact dvd_X_pow_sub_one_of_mem_irredFactors hcop hf
        exact hcop_fg.dvd_of_dvd_mul_left hdvd_prod
      have hxn_dvd : X ^ n - 1 ∣ cofactor n f * cofactor n (recipIrredFactor g) := by
        rw [← mul_cofactor_eq hcop hf, mul_comm (cofactor n f)]
        exact mul_dvd_mul_right hdvd_cof (cofactor n f)
      have hmul0 : mkPolyQuot n (cofactor n f) *
          mkPolyQuot n (cofactor n (recipIrredFactor g)) = 0 := by
        rw [← map_mul, polyQuot_eq_zero_iff_dvd₄]
        exact hxn_dvd
      calc
        mkPolyQuot n (cofactor n f) *
            ((u⁻¹ : (PolyQuot (ZMod p) n)ˣ) * mkPolyQuot n (cofactor n (recipIrredFactor g)))
            = (u⁻¹ : (PolyQuot (ZMod p) n)ˣ) *
                (mkPolyQuot n (cofactor n f) * mkPolyQuot n (cofactor n (recipIrredFactor g))) := by
              ring
        _ = 0 := by rw [hmul0, mul_zero]
    have hu_g : componentGen p F n g =
        liftPolyQuot F (mkPolyQuot n (cofactor n g)) +
          mkPolyQuot n (Polynomial.C ω) * liftPolyQuot (p := p) F 0 := by
      simp only [componentGen_def, liftPolyQuot_mk, map_zero, mul_zero, add_zero]
    have hwu_g : mkPolyQuot n (Polynomial.C ω) * componentGen p F n g =
        liftPolyQuot (p := p) F 0 +
          mkPolyQuot n (Polynomial.C ω) * liftPolyQuot F (mkPolyQuot n (cofactor n g)) := by
      simp only [componentGen_def, liftPolyQuot_mk, map_zero, zero_add]
    have hu_f : componentGen p F n f =
        liftPolyQuot F (mkPolyQuot n (cofactor n f)) +
          mkPolyQuot n (Polynomial.C ω) * liftPolyQuot (p := p) F 0 := by
      simp only [componentGen_def, liftPolyQuot_mk, map_zero, mul_zero, add_zero]
    have hwu_f : mkPolyQuot n (Polynomial.C ω) * componentGen p F n f =
        liftPolyQuot (p := p) F 0 +
          mkPolyQuot n (Polynomial.C ω) * liftPolyQuot F (mkPolyQuot n (cofactor n f)) := by
      simp only [componentGen_def, liftPolyQuot_mk, map_zero, zero_add]
    intro x hx
    rw [mem_polySympDual_iff]
    intro y hy
    rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rw [map_add (polySympForm p F ω n) y₁ y₂, LinearMap.add_apply,
      map_add (polySympForm p F ω n y₁), map_add (polySympForm p F ω n y₂)]
    have h11 : polySympForm p F ω n y₁ x₁ = 0 := by
      rw [hu_g] at hx₁; rw [hu_f] at hy₁
      exact polySympForm_fpSpan_eq_zero_of_mul_polyInvQuot_eq_zero _ _ _ _ (by simp) _ hy₁ _ hx₁
    have h12 : polySympForm p F ω n y₁ x₂ = 0 := by
      rw [hwu_g] at hx₂; rw [hu_f] at hy₁
      exact polySympForm_fpSpan_eq_zero_of_mul_polyInvQuot_eq_zero _ _ _ _
        (by simp only [zero_mul, zero_sub, neg_eq_zero]; exact hprod_zero) _ hy₁ _ hx₂
    have h21 : polySympForm p F ω n y₂ x₁ = 0 := by
      rw [hu_g] at hx₁; rw [hwu_f] at hy₂
      exact polySympForm_fpSpan_eq_zero_of_mul_polyInvQuot_eq_zero _ _ _ _
        (by simp only [zero_mul, sub_zero]; exact hprod_zero) _ hy₂ _ hx₁
    have h22 : polySympForm p F ω n y₂ x₂ = 0 := by
      rw [hwu_g] at hx₂; rw [hwu_f] at hy₂
      exact polySympForm_fpSpan_eq_zero_of_mul_polyInvQuot_eq_zero _ _ _ _ (by simp) _ hy₂ _ hx₂
    rw [h11, h12, h21, h22]
    simp
  have hle_zmod : submoduleToZModSubmodule rhs ≤
      submoduleToZModSubmodule (polySympDual (ω := ω) (componentSubmodule p F n f)) :=
    fun z hz ↦ hle hz
  refine Submodule.ext fun z ↦ ?_
  change z ∈ submoduleToZModSubmodule (polySympDual (ω := ω) (componentSubmodule p F n f)) ↔
    z ∈ submoduleToZModSubmodule rhs
  suffices hdim : Module.finrank (ZMod p) (submoduleToZModSubmodule rhs) =
      Module.finrank (ZMod p)
        (submoduleToZModSubmodule (polySympDual (ω := ω) (componentSubmodule p F n f))) by
    rw [Submodule.eq_of_le_of_finrank_eq hle_zmod hdim]
  have hle2n : 2 * f.natDegree ≤ 2 * n := by
    have hdvd := dvd_X_pow_sub_one_of_mem_irredFactors hcop hf
    have hxn_ne : (X ^ n - 1 : (ZMod p)[X]) ≠ 0 :=
      (Polynomial.monic_X_pow_sub_C (1 : ZMod p) hn0).ne_zero
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd hxn_ne
    have hdeg_xn : (X ^ n - 1 : (ZMod p)[X]).natDegree = n := by
      simpa using Polynomial.natDegree_X_pow_sub_C (n := n) (1 : ZMod p)
    rw [hdeg_xn] at hdeg
    omega
  have hdim_dual : Module.finrank (ZMod p)
      (submoduleToZModSubmodule (polySympDual (ω := ω) (componentSubmodule p F n f))) =
      2 * n - 2 * f.natDegree := by
    have hsum := finrank_add_finrank_polySympDual (ω := ω) (componentSubmodule p F n f)
    rw [finrank_componentSubmodule (ω := ω) hcop hf] at hsum
    omega
  let S : Finset (irredFactors p n) :=
    Finset.univ.filter fun g : irredFactors p n ↦ g.1 ≠ recipIrredFactor f
  let M_comp : irredFactors p n → Submodule (ZMod p) (PolyQuot F n) :=
    fun g ↦ submoduleToZModSubmodule (componentSubmodule p F n g.1)
  have hindep_M : iSupIndep M_comp := iSupIndep_zmod_componentSubmodule hcop F
  have hsup_zmod : submoduleToZModSubmodule rhs = ⨆ g ∈ S, M_comp g := by
    apply le_antisymm
    · intro x hx
      have hx' : x ∈ ⨆ g ∈ (irredFactors p n).filter (· ≠ recipIrredFactor f),
          componentSubmodule p F n g := hx
      clear hx
      induction hx' using Submodule.iSup_induction' with
      | mem g y hy =>
        by_cases hg : g ∈ (irredFactors p n).filter (· ≠ recipIrredFactor f)
        · rw [Finset.mem_filter] at hg
          refine Submodule.mem_iSup_of_mem ⟨g, hg.1⟩
            (Submodule.mem_iSup_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg.2⟩) ?_)
          rw [iSup_pos (Finset.mem_filter.mpr hg)] at hy
          exact hy
        · rw [iSup_neg hg, Submodule.mem_bot] at hy
          rw [hy]
          exact zero_mem _
      | zero => exact zero_mem _
      | add x y _ _ ihx ihy => exact Submodule.add_mem _ ihx ihy
    · refine iSup₂_le fun g hg x hx ↦ ?_
      rw [Finset.mem_filter] at hg
      exact Submodule.mem_iSup_of_mem g.1
        (Submodule.mem_iSup_of_mem (Finset.mem_filter.mpr ⟨g.2, hg.2⟩) hx)
  have hsum_fin : ∀ s : Finset (irredFactors p n),
      Module.finrank (ZMod p) ↥(⨆ g ∈ s, M_comp g) =
        ∑ g ∈ s, Module.finrank (ZMod p) (M_comp g) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.iSup_insert, Finset.sum_insert ha]
      have hdisj : Disjoint (M_comp a) (⨆ g ∈ s, M_comp g) := hindep_M.disjoint_biSup ha
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (M_comp a) (⨆ g ∈ s, M_comp g)
      rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hsup
      rw [hsup, ih]
  have hdim_rhs : Module.finrank (ZMod p) (submoduleToZModSubmodule rhs) =
      ∑ g ∈ S, 2 * g.1.natDegree := by
    rw [hsup_zmod, hsum_fin]
    exact Finset.sum_congr rfl fun g _ ↦ finrank_componentSubmodule (ω := ω) hcop g.2
  have hsum_all : ∑ g : irredFactors p n, g.1.natDegree = n := by
    have hprod_deg : (∏ g ∈ irredFactors p n, g).natDegree =
        ∑ g ∈ irredFactors p n, g.natDegree :=
      Polynomial.natDegree_prod_of_monic _ _ fun g hg ↦ monic_of_mem_irredFactors hg
    rw [prod_irredFactors hcop] at hprod_deg
    have hxn_deg : (X ^ n - 1 : (ZMod p)[X]).natDegree = n := by
      simpa using Polynomial.natDegree_X_pow_sub_C (n := n) (1 : ZMod p)
    rw [hxn_deg] at hprod_deg
    rw [← Finset.sum_coe_sort] at hprod_deg
    exact hprod_deg.symm
  have hsum_split : ∑ g : irredFactors p n, g.1.natDegree =
      (∑ g ∈ S, g.1.natDegree) + (recipIrredFactor f).natDegree := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun g : irredFactors p n ↦ g.1 ≠ recipIrredFactor f)]
    congr 1
    · have hsingle : Finset.univ.filter (fun g : irredFactors p n ↦ ¬g.1 ≠ recipIrredFactor f) =
          {⟨recipIrredFactor f, hfstar⟩} := by
        ext g
        simp [Subtype.ext_iff]
      rw [hsingle, Finset.sum_singleton]
  have hf0 : f.coeff 0 ≠ 0 :=
    coeff_zero_ne_zero_of_dvd_X_pow_sub_one hn0 (dvd_X_pow_sub_one_of_mem_irredFactors hcop hf)
  have hdeg_star : (recipIrredFactor f).natDegree = f.natDegree :=
    recipIrredFactor_natDegree hf0
  rw [hsum_all] at hsum_split
  rw [hdim_rhs, hdim_dual, ← Finset.mul_sum]
  omega

/-- Reciprocal index map `IrredSubcodeIndex p f → IrredSubcodeIndex p (recipIrredFactor f)`
sending `none` (`⟨u_f⟩`) to `none` (`⟨u_{f*}⟩`) and `some s` (`⟨(s(X) + ω) u_f⟩`) to
`some t` where `t ≡ s(X⁻¹) (mod f*)` (Lemma 4.4). -/
@[expose] noncomputable def dualIrredSubcodeIndex {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n) :
    IrredSubcodeIndex p f → IrredSubcodeIndex p (recipIrredFactor f)
  | none => none
  | some s =>
    let fstar := recipIrredFactor f
    have hfstar : fstar ∈ irredFactors p n := recipIrredFactor_mem_irredFactors hcop hf
    have hmon_star := monic_of_mem_irredFactors hfstar
    let sInv : (ZMod p)[X] :=
      (polyInvQuot n (mkPolyQuot n s.1)).out %ₘ fstar
    have hsInv_lt : sInv.natDegree < fstar.natDegree := by
      by_cases hs0 : sInv = 0
      · rw [hs0, Polynomial.natDegree_zero]
        exact natDegree_pos_of_mem_irredFactors hfstar
      · exact Polynomial.natDegree_lt_natDegree hs0
          (Polynomial.degree_modByMonic_lt _ hmon_star)
    some ⟨sInv, hsInv_lt⟩

theorem mkPolyQuot_dualIrredSubcodeIndex_mul_cofactor {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    (s : {A : (ZMod p)[X] // A.natDegree < f.natDegree}) :
    ∃ t : {A : (ZMod p)[X] // A.natDegree < (recipIrredFactor f).natDegree},
      dualIrredSubcodeIndex hcop hf (some s) = some t ∧
        mkPolyQuot n t.1 * mkPolyQuot n (cofactor n (recipIrredFactor f)) =
          polyInvQuot n (mkPolyQuot n s.1) * mkPolyQuot n (cofactor n (recipIrredFactor f)) := by
  have hfstar := recipIrredFactor_mem_irredFactors hcop hf
  have hmon_star := monic_of_mem_irredFactors hfstar
  set sInv := (polyInvQuot n (mkPolyQuot n s.1)).out %ₘ recipIrredFactor f
  have hsInv_lt : sInv.natDegree < (recipIrredFactor f).natDegree := by
    by_cases hs0 : sInv = 0
    · rw [hs0, Polynomial.natDegree_zero]
      exact natDegree_pos_of_mem_irredFactors hfstar
    · exact Polynomial.natDegree_lt_natDegree hs0
        (Polynomial.degree_modByMonic_lt _ hmon_star)
  refine ⟨⟨sInv, hsInv_lt⟩, rfl, ?_⟩
  set P := (polyInvQuot n (mkPolyQuot n s.1)).out
  have hP_mk : mkPolyQuot n P = polyInvQuot n (mkPolyQuot n s.1) := Submodule.Quotient.mk_out _
  have hdiv : P %ₘ recipIrredFactor f + recipIrredFactor f * (P /ₘ recipIrredFactor f) = P := by
    rw [Polynomial.modByMonic_eq_sub_mul_div P (recipIrredFactor f), sub_add_cancel]
  have hquot : mkPolyQuot n (P %ₘ recipIrredFactor f) *
      mkPolyQuot n (cofactor n (recipIrredFactor f)) =
      mkPolyQuot n P * mkPolyQuot n (cofactor n (recipIrredFactor f)) := by
    have hmul_zero : mkPolyQuot n (recipIrredFactor f * (P /ₘ recipIrredFactor f)) *
        mkPolyQuot n (cofactor n (recipIrredFactor f)) = 0 := by
      rw [← map_mul, polyQuot_eq_zero_iff_dvd₄]
      have heq : recipIrredFactor f * (P /ₘ recipIrredFactor f) *
          cofactor n (recipIrredFactor f) =
          (recipIrredFactor f * cofactor n (recipIrredFactor f)) * (P /ₘ recipIrredFactor f) := by
        ring
      rw [heq, mul_cofactor_eq hcop hfstar]
      exact dvd_mul_right _ _
    calc
      mkPolyQuot n (P %ₘ recipIrredFactor f) * mkPolyQuot n (cofactor n (recipIrredFactor f))
          = (mkPolyQuot n (P %ₘ recipIrredFactor f) +
              mkPolyQuot n (recipIrredFactor f * (P /ₘ recipIrredFactor f))) *
              mkPolyQuot n (cofactor n (recipIrredFactor f)) := by
            rw [add_mul, hmul_zero, add_zero]
      _ = mkPolyQuot n P * mkPolyQuot n (cofactor n (recipIrredFactor f)) := by
            rw [← map_add, hdiv]
  rwa [hP_mk] at hquot

private theorem disjoint_biSup_ne_componentSubmodule {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n) :
    Disjoint
      (⨆ g ∈ (irredFactors p n).filter (· ≠ f), componentSubmodule p F n g)
      (componentSubmodule p F n f) := by
  rw [Submodule.disjoint_def]
  intro x hx1 hx2
  have hindep := iSupIndep_def.mp (iSupIndep_zmod_componentSubmodule hcop F) ⟨f, hf⟩
  have hmem_biSup : x ∈ ⨆ (g : irredFactors p n) (_ : g ≠ ⟨f, hf⟩),
      submoduleToZModSubmodule (componentSubmodule p F n g.1) := by
    clear hx2
    induction hx1 using Submodule.iSup_induction' with
    | mem g y hy =>
      by_cases hg : g ∈ (irredFactors p n).filter (· ≠ f)
      · rw [iSup_pos hg] at hy
        rcases Finset.mem_filter.mp hg with ⟨hg1, hg2⟩
        have hne : (⟨g, hg1⟩ : irredFactors p n) ≠ ⟨f, hf⟩ :=
          fun h ↦ hg2 (congrArg Subtype.val h)
        exact Submodule.mem_iSup_of_mem ⟨g, hg1⟩ (Submodule.mem_iSup_of_mem hne hy)
      · rw [iSup_neg hg, Submodule.mem_bot] at hy
        rw [hy]
        exact zero_mem _
    | zero => exact zero_mem _
    | add a b _ _ iha ihb => exact Submodule.add_mem _ iha ihb
  exact (Submodule.disjoint_def.mp hindep) x hx2 hmem_biSup

/-- **Lemma 4.4**:
For any irreducible factor `f ∈ irredFactors p n` and any proper nonzero additive cyclic subcode
`M = canonicalIrredSubcode p F ω n f idx < N_f`, its symplectic dual is
`(⨁_{g ≠ f*} N_g) ⊕ canonicalIrredSubcode p F ω n f* (dualIrredSubcodeIndex hcop hf idx)`. -/
theorem polySympDual_canonicalIrredSubcode {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n) (idx : IrredSubcodeIndex p f) :
    polySympDual (ω := ω) (canonicalIrredSubcode p F ω n f idx) =
      (⨆ g ∈ (irredFactors p n).filter (· ≠ recipIrredFactor f),
        componentSubmodule p F n g) ⊔
      canonicalIrredSubcode p F ω n (recipIrredFactor f) (dualIrredSubcodeIndex hcop hf idx) := by
  let _ : FiniteDimensional (ZMod p) F := finiteDimensional_of_quadraticBasis p F ω
  let _ : FiniteDimensional (ZMod p) (PolyQuot F n) :=
    ((TauCeti.cyclicQuotLinearEquiv F n).restrictScalars (ZMod p)).finiteDimensional
  have hn0 : n ≠ 0 := NeZero.ne n
  have hfstar := recipIrredFactor_mem_irredFactors hcop hf
  let M := canonicalIrredSubcode p F ω n f idx
  let M' := canonicalIrredSubcode p F ω n (recipIrredFactor f) (dualIrredSubcodeIndex hcop hf idx)
  let Nrest := ⨆ g ∈ (irredFactors p n).filter (· ≠ recipIrredFactor f),
    componentSubmodule p F n g
  have hM_le_Nf : M ≤ componentSubmodule p F n f :=
    (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop hf idx).1.le
  have hNrest_le : Nrest ≤ polySympDual (ω := ω) M := by
    dsimp only [Nrest]
    rw [← polySympDual_componentSubmodule (ω := ω) hcop hf]
    exact fun x hx y hy ↦ hx y (hM_le_Nf hy)
  have hM'_le : M' ≤ polySympDual (ω := ω) M := by
    cases idx with
    | none =>
      have hgen : canonicalIrredGenElem p F ω n f none =
          liftPolyQuot F (mkPolyQuot n (cofactor n f)) +
            mkPolyQuot n (Polynomial.C ω) * liftPolyQuot (p := p) F 0 := by
        simp only [canonicalIrredGenElem_def, componentGen_def, liftPolyQuot_mk,
          map_zero, mul_zero, add_zero]
      have hgen' : canonicalIrredGenElem p F ω n (recipIrredFactor f) none =
          liftPolyQuot F (mkPolyQuot n (cofactor n (recipIrredFactor f))) +
            mkPolyQuot n (Polynomial.C ω) * liftPolyQuot (p := p) F 0 := by
        simp only [canonicalIrredGenElem_def, componentGen_def, liftPolyQuot_mk,
          map_zero, mul_zero, add_zero]
      intro y hy
      rw [mem_polySympDual_iff]
      intro x hx
      have hy' : y ∈ canonicalIrredSubcode p F ω n (recipIrredFactor f) none := hy
      have hx' : x ∈ canonicalIrredSubcode p F ω n f none := hx
      rw [canonicalIrredSubcode_def, hgen'] at hy'
      rw [canonicalIrredSubcode_def, hgen] at hx'
      exact polySympForm_fpSpan_eq_zero_of_mul_polyInvQuot_eq_zero _ _ _ _ (by simp) _ hx' _ hy'
    | some s =>
      obtain ⟨t, ht_eq, ht_mul⟩ := mkPolyQuot_dualIrredSubcodeIndex_mul_cofactor hcop hf s
      have hgen : canonicalIrredGenElem p F ω n f (some s) =
          liftPolyQuot F (mkPolyQuot n s.1 * mkPolyQuot n (cofactor n f)) +
            mkPolyQuot n (Polynomial.C ω) * liftPolyQuot F (mkPolyQuot n (cofactor n f)) := by
        simp only [canonicalIrredGenElem_def, componentGen_def, zmodPoly_smul_def, liftPolyQuot_mk,
          map_mul]
      have hgen' : canonicalIrredGenElem p F ω n (recipIrredFactor f) (some t) =
          liftPolyQuot F (mkPolyQuot n t.1 * mkPolyQuot n (cofactor n (recipIrredFactor f))) +
            mkPolyQuot n (Polynomial.C ω) *
              liftPolyQuot F (mkPolyQuot n (cofactor n (recipIrredFactor f))) := by
        simp only [canonicalIrredGenElem_def, componentGen_def, zmodPoly_smul_def, liftPolyQuot_mk,
          map_mul]
      have horth : mkPolyQuot n (cofactor n f) *
          polyInvQuot n (mkPolyQuot n t.1 * mkPolyQuot n (cofactor n (recipIrredFactor f))) -
          (mkPolyQuot n s.1 * mkPolyQuot n (cofactor n f)) *
            polyInvQuot n (mkPolyQuot n (cofactor n (recipIrredFactor f))) = 0 := by
        have hinv_t : polyInvQuot n
            (mkPolyQuot n t.1 * mkPolyQuot n (cofactor n (recipIrredFactor f))) =
            mkPolyQuot n s.1 * polyInvQuot n (mkPolyQuot n (cofactor n (recipIrredFactor f))) := by
          calc
            polyInvQuot n (mkPolyQuot n t.1 * mkPolyQuot n (cofactor n (recipIrredFactor f)))
                = polyInvQuot n (polyInvQuot n (mkPolyQuot n s.1) *
                    mkPolyQuot n (cofactor n (recipIrredFactor f))) := by rw [ht_mul]
            _ = polyInvQuot n (polyInvQuot n (mkPolyQuot n s.1)) *
                  polyInvQuot n (mkPolyQuot n (cofactor n (recipIrredFactor f))) := map_mul _ _ _
            _ = mkPolyQuot n s.1 *
                  polyInvQuot n (mkPolyQuot n (cofactor n (recipIrredFactor f))) := by
                rw [polyInvQuot_involutive]
        rw [hinv_t]
        ring
      intro y hy
      rw [mem_polySympDual_iff]
      intro x hx
      have hy' : y ∈ canonicalIrredSubcode p F ω n (recipIrredFactor f) (some t) := by
        have hy0 : y ∈ M' := hy
        dsimp only [M'] at hy0
        rwa [ht_eq] at hy0
      have hx' : x ∈ canonicalIrredSubcode p F ω n f (some s) := hx
      rw [canonicalIrredSubcode_def, hgen] at hx'
      rw [canonicalIrredSubcode_def, hgen'] at hy'
      exact polySympForm_fpSpan_eq_zero_of_mul_polyInvQuot_eq_zero _ _ _ _ horth _ hx' _ hy'
  have hle : Nrest ⊔ M' ≤ polySympDual (ω := ω) M := sup_le hNrest_le hM'_le
  have hle_zmod : submoduleToZModSubmodule (Nrest ⊔ M') ≤
      submoduleToZModSubmodule (polySympDual (ω := ω) M) := fun z hz ↦ hle hz
  refine Submodule.ext fun z ↦ ?_
  change z ∈ submoduleToZModSubmodule (polySympDual (ω := ω) M) ↔
    z ∈ submoduleToZModSubmodule (Nrest ⊔ M')
  suffices hdim : Module.finrank (ZMod p) (submoduleToZModSubmodule (Nrest ⊔ M')) =
      Module.finrank (ZMod p) (submoduleToZModSubmodule (polySympDual (ω := ω) M)) by
    rw [Submodule.eq_of_le_of_finrank_eq hle_zmod hdim]
  have hM_lt := canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop hf idx
  have hM'_lt := canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop hfstar
    (dualIrredSubcodeIndex hcop hf idx)
  have hfin_of_lt : ∀ {g : (ZMod p)[X]} (hg : g ∈ irredFactors p n)
      {C : Submodule (ZMod p)[X] (PolyQuot F n)},
      C < componentSubmodule p F n g → C ≠ ⊥ →
      Module.finrank (ZMod p) (submoduleToZModSubmodule C) = g.natDegree := by
    intro g hg C hlt hne
    have hex : ∃ r ∈ C, r ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (eq_bot_iff.mpr fun r hr ↦ by simp [hall r hr])
    obtain ⟨r, hrC, hr0⟩ := hex
    exact (eq_fpSpan_and_finrank_of_lt_componentSubmodule (ω := ω) hcop hg hlt hrC hr0).2
  have hle2n : 2 * f.natDegree ≤ 2 * n := by
    have hdvd := dvd_X_pow_sub_one_of_mem_irredFactors hcop hf
    have hxn_ne : (X ^ n - 1 : (ZMod p)[X]) ≠ 0 :=
      (Polynomial.monic_X_pow_sub_C (1 : ZMod p) hn0).ne_zero
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd hxn_ne
    have hdeg_xn : (X ^ n - 1 : (ZMod p)[X]).natDegree = n := by
      simpa using Polynomial.natDegree_X_pow_sub_C (n := n) (1 : ZMod p)
    rw [hdeg_xn] at hdeg
    omega
  have hdim_M : Module.finrank (ZMod p) (submoduleToZModSubmodule M) = f.natDegree :=
    hfin_of_lt hf hM_lt.1 hM_lt.2
  have hdim_M' : Module.finrank (ZMod p) (submoduleToZModSubmodule M') =
      (recipIrredFactor f).natDegree :=
    hfin_of_lt hfstar hM'_lt.1 hM'_lt.2
  have hdim_dual : Module.finrank (ZMod p) (submoduleToZModSubmodule (polySympDual (ω := ω) M)) =
      2 * n - f.natDegree := by
    have hsum := finrank_add_finrank_polySympDual (ω := ω) M
    rw [hdim_M] at hsum
    omega
  have hdim_Nrest : Module.finrank (ZMod p) (submoduleToZModSubmodule Nrest) =
      2 * n - 2 * f.natDegree := by
    have h1 := polySympDual_componentSubmodule (ω := ω) hcop hf
    have hsum := finrank_add_finrank_polySympDual (ω := ω) (componentSubmodule p F n f)
    rw [h1, finrank_componentSubmodule (ω := ω) hcop hf] at hsum
    dsimp only [Nrest]
    omega
  have hdisj : Disjoint (submoduleToZModSubmodule Nrest) (submoduleToZModSubmodule M') := by
    rw [Submodule.disjoint_def]
    intro x hxN hxM'
    exact (Submodule.disjoint_def.mp (disjoint_biSup_ne_componentSubmodule hcop hfstar))
      x hxN (hM'_lt.1.le hxM')
  have hsup_eq : submoduleToZModSubmodule (Nrest ⊔ M') =
      submoduleToZModSubmodule Nrest ⊔ submoduleToZModSubmodule M' := by
    ext x
    simp only [mem_submoduleToZModSubmodule, Submodule.mem_sup]
  have hdim_lhs : Module.finrank (ZMod p) (submoduleToZModSubmodule (Nrest ⊔ M')) =
      Module.finrank (ZMod p) (submoduleToZModSubmodule Nrest) +
        Module.finrank (ZMod p) (submoduleToZModSubmodule M') := by
    rw [hsup_eq]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      (submoduleToZModSubmodule Nrest) (submoduleToZModSubmodule M')
    rw [hdisj.eq_bot, finrank_bot, add_zero] at h1
    exact h1
  have hf0 : f.coeff 0 ≠ 0 :=
    coeff_zero_ne_zero_of_dvd_X_pow_sub_one hn0 (dvd_X_pow_sub_one_of_mem_irredFactors hcop hf)
  rw [hdim_lhs, hdim_Nrest, hdim_M', recipIrredFactor_natDegree hf0, hdim_dual]
  omega

/-- Local component generator triple for the symplectic dual `(polySympDual C) ⊓ N_f`
(Theorem 4.5):
- `g_f = k_f = h_f = 0` if `C_{f*} = N_{f*}`,
- `g_f = h_f = u_f, k_f = 0` if `C_{f*} = ⊥`,
- `g_f = t_f u_f, k_f = u_f, h_f = 0` if `C_{f*} = ⟨(s_{f*} + ω) u_{f*}⟩`,
- `g_f = u_f, k_f = 0, h_f = 0` if `C_{f*} = ⟨u_{f*}⟩`. -/
@[expose] noncomputable def dualComponentGenTriple {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) : ComponentGenTriple p := by
  classical
  let fstar := recipIrredFactor f
  have hfstar : fstar ∈ irredFactors p n := recipIrredFactor_mem_irredFactors hcop hf
  let Cfstar := C ⊓ componentSubmodule p F n fstar
  exact if hbot : Cfstar = ⊥ then
    { g := cofactor n f, k := 0, h := cofactor n f }
  else if hlt : Cfstar < componentSubmodule p F n fstar then
    let idxStar := Classical.choose (exists_canonicalIrredSubcode_eq (ω := ω) hcop hfstar hlt hbot)
    let idx := recipIrredFactor_involutive_of_mem hcop hf ▸
      dualIrredSubcodeIndex hcop hfstar idxStar
    match idx with
    | none => { g := cofactor n f, k := 0, h := 0 }
    | some t => { g := t.1 * cofactor n f, k := cofactor n f, h := 0 }
  else
    { g := 0, k := 0, h := 0 }

theorem dualComponentGenTriple_def {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) :
    dualComponentGenTriple (ω := ω) hcop hf C =
      by
        classical
        let fstar := recipIrredFactor f
        have hfstar : fstar ∈ irredFactors p n := recipIrredFactor_mem_irredFactors hcop hf
        let Cfstar := C ⊓ componentSubmodule p F n fstar
        exact if hbot : Cfstar = ⊥ then
          { g := cofactor n f, k := 0, h := cofactor n f }
        else if hlt : Cfstar < componentSubmodule p F n fstar then
          let idxStar :=
            Classical.choose (exists_canonicalIrredSubcode_eq (ω := ω) hcop hfstar hlt hbot)
          let idx := recipIrredFactor_involutive_of_mem hcop hf ▸
            dualIrredSubcodeIndex hcop hfstar idxStar
          match idx with
          | none => { g := cofactor n f, k := 0, h := 0 }
          | some t => { g := t.1 * cofactor n f, k := cofactor n f, h := 0 }
        else
          { g := 0, k := 0, h := 0 } := by rfl

/-- Generator triple of the symplectic dual `polySympDual C` (Theorem 4.5). -/
@[expose] noncomputable def dualGenTriple {p n : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) : ComponentGenTriple p :=
  { g := ∑ f : irredFactors p n, (dualComponentGenTriple (ω := ω) hcop f.2 C).g
    k := ∑ f : irredFactors p n, (dualComponentGenTriple (ω := ω) hcop f.2 C).k
    h := ∑ f : irredFactors p n, (dualComponentGenTriple (ω := ω) hcop f.2 C).h }

private theorem canonicalIrredSubcode_cast {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} {n : ℕ}
    {f₁ f₂ : (ZMod p)[X]} (heq : f₁ = f₂) (idx : IrredSubcodeIndex p f₁) :
    canonicalIrredSubcode p F ω n f₁ idx = canonicalIrredSubcode p F ω n f₂ (heq ▸ idx) := by
  subst heq
  rfl

private theorem polyTripleCode_match_idx {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} {n : ℕ}
    (f : (ZMod p)[X]) (idx : IrredSubcodeIndex p f) :
    polyTripleCode F ω n
      (match idx with
      | none => { g := cofactor n f, k := 0, h := 0 }
      | some t => { g := t.1 * cofactor n f, k := cofactor n f, h := 0 }) =
      canonicalIrredSubcode p F ω n f idx := by
  have hbot0 : fpSpan (p := p) (0 : PolyQuot F n) = ⊥ := by
    ext z; simp [fpSpan_def]
  cases idx with
  | none =>
    simp only [canonicalIrredSubcode_def, canonicalIrredGenElem_def, polyTripleCode_def,
      componentGen_def, Polynomial.map_zero, map_zero, mul_zero, add_zero, hbot0,
      sup_bot_eq]
  | some t =>
    simp only [canonicalIrredSubcode_def, canonicalIrredGenElem_def, polyTripleCode_def,
      componentGen_def, zmodPoly_smul_def, Polynomial.map_zero, map_zero, mul_zero,
      Polynomial.map_mul, map_add, map_mul, hbot0, sup_bot_eq]

theorem polySympDual_inf_componentSubmodule {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) :
    polySympDual (ω := ω) C ⊓ componentSubmodule p F n f =
      polyTripleCode F ω n (dualComponentGenTriple (ω := ω) hcop hf C) := by
  classical
  have hfstar := recipIrredFactor_mem_irredFactors hcop hf
  have hinv := recipIrredFactor_involutive_of_mem hcop hf
  let Cfstar := C ⊓ componentSubmodule p F n (recipIrredFactor f)
  have hcomp_eq : polySympDual (ω := ω) C ⊓ componentSubmodule p F n f =
      polySympDual (ω := ω) Cfstar ⊓ componentSubmodule p F n f := by
    apply le_antisymm
    · refine le_inf ?_ inf_le_right
      intro y hy x hx
      exact hy.1 x hx.1
    · refine le_inf ?_ inf_le_right
      intro y hy x hx
      have hint := iSupIndep_component_inf hcop F C
      have hxsup : x ∈ ⨆ g : irredFactors p n, C ⊓ componentSubmodule p F n g.1 := by
        rw [hint.2]; exact hx
      induction hxsup using Submodule.iSup_induction' with
      | mem g z hz =>
        by_cases hgf : g.1 = recipIrredFactor f
        · have hz' : z ∈ Cfstar := by simpa [Cfstar, hgf] using hz
          exact hy.1 z hz'
        · have hgstar_ne : f ≠ recipIrredFactor g.1 := by
            intro hfeq
            apply hgf
            rw [hfeq, recipIrredFactor_involutive_of_mem hcop g.2]
          have hy_in_dual : y ∈ polySympDual (ω := ω) (componentSubmodule p F n g.1) := by
            rw [polySympDual_componentSubmodule (ω := ω) hcop g.2]
            exact Submodule.mem_iSup_of_mem f (Submodule.mem_iSup_of_mem
              (Finset.mem_filter.mpr ⟨hf, hgstar_ne⟩) hy.2)
          exact hy_in_dual z hz.2
      | zero => simp
      | add a b ha hb iha ihb =>
        rw [hint.2] at ha hb
        rw [map_add (polySympForm p F ω n) a b, LinearMap.add_apply, iha ha, ihb hb, add_zero]
  rw [hcomp_eq]
  dsimp only [dualComponentGenTriple]
  by_cases hbot : Cfstar = ⊥
  · rw [dite_eq_left hbot]
    have hdual_bot : polySympDual (ω := ω) (⊥ : Submodule (ZMod p)[X] (PolyQuot F n)) = ⊤ := by
      ext z; simp [mem_polySympDual_iff]
    rw [hbot, hdual_bot, top_inf_eq,
      componentSubmodule_eq_sup_fpSpan (ω := ω) hcop hf,
      polyTripleCode_def, componentGen_def]
    simp
  · rw [dite_eq_right hbot]
    by_cases hlt : Cfstar < componentSubmodule p F n (recipIrredFactor f)
    · rw [dite_eq_left hlt]
      set idxStar :=
        Classical.choose (exists_canonicalIrredSubcode_eq (ω := ω) hcop hfstar hlt hbot)
      have hCfstar : Cfstar = canonicalIrredSubcode p F ω n (recipIrredFactor f) idxStar :=
        Classical.choose_spec (exists_canonicalIrredSubcode_eq (ω := ω) hcop hfstar hlt hbot)
      have hdual_M : polySympDual (ω := ω) Cfstar =
          (⨆ g ∈ (irredFactors p n).filter (· ≠ recipIrredFactor (recipIrredFactor f)),
            componentSubmodule p F n g) ⊔
          canonicalIrredSubcode p F ω n (recipIrredFactor (recipIrredFactor f))
            (dualIrredSubcodeIndex hcop hfstar idxStar) := by
        rw [hCfstar]
        exact polySympDual_canonicalIrredSubcode (ω := ω) hcop hfstar idxStar
      rw [hdual_M,
        canonicalIrredSubcode_cast (ω := ω) hinv (dualIrredSubcodeIndex hcop hfstar idxStar)]
      simp only [hinv]
      let idx := recipIrredFactor_involutive_of_mem hcop hf ▸
        dualIrredSubcodeIndex hcop hfstar idxStar
      let sub := canonicalIrredSubcode p F ω n f idx
      have hsub_le : sub ≤ componentSubmodule p F n f :=
        (canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop hf idx).1.le
      have hinf_eq : ((⨆ g ∈ (irredFactors p n).filter (· ≠ f),
          componentSubmodule p F n g) ⊔ sub) ⊓ componentSubmodule p F n f = sub := by
        apply le_antisymm
        · rintro x ⟨hx_sup, hx_Nf⟩
          rcases Submodule.mem_sup.mp hx_sup with ⟨a, ha, b, hb, rfl⟩
          have ha_Nf : a ∈ componentSubmodule p F n f := by
            have hab : a = (a + b) - b := (add_sub_cancel_right a b).symm
            rw [hab]
            exact (componentSubmodule p F n f).sub_mem hx_Nf (hsub_le hb)
          have ha0 : a = 0 :=
            (Submodule.disjoint_def.mp (disjoint_biSup_ne_componentSubmodule hcop hf)) a ha ha_Nf
          rw [ha0, zero_add]
          exact hb
        · exact le_inf le_sup_right hsub_le
      rw [hinf_eq]
      exact (polyTripleCode_match_idx (ω := ω) f idx).symm
    · rw [dite_eq_right hlt]
      have htop : Cfstar = componentSubmodule p F n (recipIrredFactor f) :=
        eq_of_le_of_not_lt inf_le_right hlt
      have hdual_top : polySympDual (ω := ω) Cfstar =
          ⨆ g ∈ (irredFactors p n).filter (· ≠ recipIrredFactor (recipIrredFactor f)),
            componentSubmodule p F n g := by
        rw [htop]
        exact polySympDual_componentSubmodule (ω := ω) hcop hfstar
      rw [hdual_top, hinv, (disjoint_biSup_ne_componentSubmodule hcop hf).eq_bot]
      ext z
      simp [polyTripleCode_def, fpSpan_def, mkPolyQuot_apply]

theorem dualComponentGenTriple_eq_componentGenTriple {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    {f : (ZMod p)[X]} (hf : f ∈ irredFactors p n)
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) :
    dualComponentGenTriple (ω := ω) hcop hf C =
      componentGenTriple (ω := ω) hcop hf
        (polySympDual (ω := ω) C ⊓ componentSubmodule p F n f) := by
  classical
  have hinf := polySympDual_inf_componentSubmodule (ω := ω) hcop hf C
  rw [hinf]
  dsimp only [dualComponentGenTriple]
  split_ifs with hbot hlt
  · have htop_eq : polyTripleCode F ω n { g := cofactor n f, k := 0, h := cofactor n f } =
        componentSubmodule p F n f := by
      rw [polyTripleCode_def, componentSubmodule_eq_sup_fpSpan (ω := ω) hcop hf, componentGen_def]
      simp
    rw [htop_eq, componentGenTriple_def]
    have hne_bot : componentSubmodule p F n f ≠ ⊥ := by
      intro h0
      apply componentGen_ne_zero (p := p) (F := F) (n := n) hcop hf
      have hm := componentGen_mem_componentSubmodule F n f
      rw [h0, Submodule.mem_bot] at hm
      exact hm
    rw [dite_eq_right hne_bot, dite_eq_right (lt_irrefl _)]
  · let idx := recipIrredFactor_involutive_of_mem hcop hf ▸
      dualIrredSubcodeIndex hcop (recipIrredFactor_mem_irredFactors hcop hf)
        (Classical.choose (exists_canonicalIrredSubcode_eq (ω := ω) hcop
          (recipIrredFactor_mem_irredFactors hcop hf) hlt hbot))
    change ((match idx with
        | none => { g := cofactor n f, k := 0, h := 0 }
        | some t => { g := t.1 * cofactor n f, k := cofactor n f, h := 0 }) :
          ComponentGenTriple p) =
      componentGenTriple (ω := ω) hcop hf
        (polyTripleCode F ω n ((match idx with
          | none => { g := cofactor n f, k := 0, h := 0 }
          | some t => { g := t.1 * cofactor n f, k := cofactor n f, h := 0 }) :
            ComponentGenTriple p))
    rw [polyTripleCode_match_idx (ω := ω) f idx, componentGenTriple_def]
    have hlt_ne := canonicalIrredSubcode_lt_and_ne_bot (ω := ω) hcop hf idx
    rw [dite_eq_right hlt_ne.2, dite_eq_left hlt_ne.1]
    have hchoose :
        Classical.choose (exists_canonicalIrredSubcode_eq (ω := ω) hcop hf hlt_ne.1 hlt_ne.2) =
        idx :=
      canonicalIrredSubcode_injective (ω := ω) hcop hf
        (Classical.choose_spec
          (exists_canonicalIrredSubcode_eq (ω := ω) hcop hf hlt_ne.1 hlt_ne.2)).symm
    rw [hchoose]
    rfl
  · have hbot_eq :
        polyTripleCode F ω n ({ g := 0, k := 0, h := 0 } : ComponentGenTriple p) = ⊥ := by
      ext z; simp [polyTripleCode_def, fpSpan_def, mkPolyQuot_apply]
    rw [hbot_eq, componentGenTriple_def, dite_eq_left rfl]

theorem dualGenTriple_eq_canonicalGenTriple {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) :
    dualGenTriple (ω := ω) hcop C = canonicalGenTriple (ω := ω) hcop (polySympDual (ω := ω) C) := by
  dsimp only [dualGenTriple]
  rw [canonicalGenTriple_def]
  simp [dualComponentGenTriple_eq_componentGenTriple]

/-- **Theorem 4.5**:
For any additive cyclic code `C ≤ PolyQuot F n`, its symplectic dual is generated by the
explicit generator triple `dualGenTriple hcop C`:
`polySympDual C = polyTripleCode F ω n (dualGenTriple hcop C)`. -/
theorem polySympDual_eq_polyTripleCode {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hcop : Nat.Coprime n p)
    {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω]
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) :
    polySympDual (ω := ω) C = polyTripleCode F ω n (dualGenTriple (ω := ω) hcop C) := by
  rw [dualGenTriple_eq_canonicalGenTriple]
  exact eq_polyTripleCode_canonicalGenTriple (ω := ω) hcop (polySympDual (ω := ω) C)

end SymplecticDualStructure

end Papers.arxiv_2301_00753
