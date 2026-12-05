module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. I. Efimov, A. P. Petravchuk, M. S.
   Sydorov, "Centralizers of Jacobian derivations", arXiv:2311.04866v1,
   https://arxiv.org/abs/2311.04866v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Papers.arxiv_2311_04866.CentralizerCriterion

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Freeness and Rank of Centralizers of Jacobian Derivations

This module formalizes Section 3 of `arXiv:2311.04866` (*On structure of centralizers of
Jacobian derivations*, `main.tex:401-414`):

- **Section 3 Theorem** (`main.tex:402-404`):
  `Papers.«arxiv-2311.04866».centralizer_free_and_finrank_eq_one_or_two` — over an algebraically
  closed field $\mathbb{K}$ of characteristic zero, if $f \in \mathbb{K}[x, y] \setminus \mathbb{K}$
  is a nonconstant polynomial and $p \in \mathbb{K}[x, y]$ is a generative closed polynomial for
  $f$, then the centralizer $C_{W_2(\mathbb{K})}(D_f)$ is a free $\mathbb{K}[p]$-module of rank
  $1$ or $2$.
- **Rank-1, Rank-2, and Generative-Closed Witnesses**:
  - `Papers.«arxiv-2311.04866».jacobianDeriv_mem_centralizer_of_isGenerativeClosedFor`: $D_p \in
    C_{W_2(\mathbb{K})}(D_f)$ always belongs to the centralizer.
  - `Papers.«arxiv-2311.04866».exists_isGenerativeClosedFor`: every bivariate polynomial
    $f \in \mathbb{K}[x, y]$ admits a generative closed polynomial $p \in \mathbb{K}[x, y]$
    (Section 1, `main.tex:151-152`).
  - `Papers.«arxiv-2311.04866».isClosedPolynomial_examplePolyG`,
    `Papers.«arxiv-2311.04866».examplePolyG_centralizer_finrank_eq_two`, and
    `Papers.«arxiv-2311.04866».examplePolyG_centralizer_finrank_eq_two_self`: for the Section 2
    example $g(x, y) = x^3(x - 1)y^2$, $g$ is closed and $C_{W_2(\mathbb{K})}(D_g)$ is a free
    $\mathbb{K}[g]$-module of rank $2$.
-/

@[expose] public section

namespace Papers.arxiv_2311_04866

open MvPolynomial
open scoped Polynomial

section ModuleStructure

/-- If $p$ is a generative closed polynomial for $f$, then $\mathbb{K}[p] \subseteq \ker(D_f)$. -/
theorem adjoin_le_kerSubalgebra_of_isGenerativeClosedFor {K : Type*} [CommRing K]
    {p f : MvPolynomial (Fin 2) K} (hgen : IsGenerativeClosedFor p f) :
    Algebra.adjoin K ({p} : Set (MvPolynomial (Fin 2) K)) ≤ (jacobianDeriv f).kerSubalgebra := by
  obtain ⟨_, θ, hθ⟩ := hgen
  rw [Algebra.adjoin_le_iff]
  rintro x hx
  rw [Set.mem_singleton_iff.mp hx]
  change p ∈ (jacobianDeriv f).kerSubalgebra
  rw [Derivation.mem_kerSubalgebra_iff, ← hθ, jacobianDeriv_aeval, smul_apply, smul_eq_mul,
    jacobianDeriv_self, mul_zero]

/-- If $p$ is a generative closed polynomial for $f$, then $D_p \in C_{W_2(\mathbb{K})}(D_f)$. -/
theorem jacobianDeriv_mem_centralizer_of_isGenerativeClosedFor {K : Type*} [CommRing K]
    {p f : MvPolynomial (Fin 2) K} (hgen : IsGenerativeClosedFor p f) :
    jacobianDeriv p ∈ centralizer (jacobianDeriv f) := by
  obtain ⟨_, θ, hθ⟩ := hgen
  rw [mem_centralizer_iff, ← hθ, jacobianDeriv_aeval]
  have h1 := commutator_smul_smul (jacobianDeriv p) (jacobianDeriv p)
    (1 : MvPolynomial (Fin 2) K) (Polynomial.aeval p (Polynomial.derivative θ))
  simp only [one_smul, Derivation.map_one_eq_zero, mul_zero, zero_smul, sub_zero, lie_self,
    smul_zero, add_zero, derivation_aeval, jacobianDeriv_self, one_mul] at h1
  exact h1

/-- Canonical $\mathbb{K}[p]$-module structure on $C_{W_2(\mathbb{K})}(D_f)$ when $p$ is a
generative closed polynomial for $f$. -/
@[instance_reducible]
noncomputable def moduleAdjoinCentralizerOfIsGenerativeClosedFor {K : Type*} [CommRing K]
    {p f : MvPolynomial (Fin 2) K} (hgen : IsGenerativeClosedFor p f) :
    Module (Algebra.adjoin K ({p} : Set (MvPolynomial (Fin 2) K)))
      (centralizer (jacobianDeriv f)) :=
  Module.compHom (centralizer (jacobianDeriv f))
    (Subalgebra.inclusion (adjoin_le_kerSubalgebra_of_isGenerativeClosedFor hgen)).toRingHom

end ModuleStructure

section DegreeObstruction

private noncomputable def evalVar1Rank {K : Type*} [CommRing K] (y₀ : K) :
    MvPolynomial (Fin 2) K →ₐ[K] K[X] :=
  MvPolynomial.aeval ![Polynomial.X, Polynomial.C y₀]

private noncomputable def finOneAlgEquivPolyRank (K : Type*) [CommRing K] :
    MvPolynomial (Fin 1) K ≃ₐ[K] K[X] :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X))
    (Polynomial.aeval (X (0 : Fin 1)))
    (Polynomial.algHom_ext (by simp))
    (MvPolynomial.algHom_ext fun i ↦ by fin_cases i; simp)

private lemma not_poly_aeval_dvd_pderiv_zero {K : Type*} [Field K] [IsAlgClosed K]
    {p : MvPolynomial (Fin 2) K} (hp0 : pderiv 0 p ≠ 0) {b : K[X]} (hb_pos : 0 < b.natDegree) :
    ¬ (Polynomial.aeval p b ∣ pderiv 0 p) := by
  classical
  rintro ⟨q, hq⟩
  let e : MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial (MvPolynomial (Fin 1) K) :=
    MvPolynomial.finSuccEquiv K 1
  let e1 : MvPolynomial (Fin 1) K ≃ₐ[K] K[X] := finOneAlgEquivPolyRank K
  have he_eval : ∀ (y₀ : K) (r : MvPolynomial (Fin 2) K),
      evalVar1Rank y₀ r = ((e r).map e1.toRingHom).map (Polynomial.evalRingHom y₀) := by
    intro y₀ r
    let phi : MvPolynomial (Fin 2) K →ₐ[K] K[X] :=
      (Polynomial.mapAlgHom (Polynomial.aeval y₀)).comp
        ((Polynomial.mapAlgHom e1.toAlgHom).comp e.toAlgHom)
    have hphi : evalVar1Rank y₀ = phi := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      fin_cases i
      · simp [phi, e, evalVar1Rank, MvPolynomial.finSuccEquiv_X_zero]
      · have h1 : (MvPolynomial.finSuccEquiv K 1) (X (1 : Fin 2)) = Polynomial.C (X (0 : Fin 1)) :=
          MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))
        simp [phi, e, e1, evalVar1Rank, h1, finOneAlgEquivPolyRank]
    exact congrArg (fun f : MvPolynomial (Fin 2) K →ₐ[K] K[X] ↦ f r) hphi
  have he_pderiv : ∀ q' : MvPolynomial (Fin 2) K,
      e (pderiv 0 q') = Polynomial.derivative (e q') := by
    intro q'
    induction q' using MvPolynomial.induction_on with
    | C a =>
      have heC : e (C a) = Polynomial.C (C a) := by simp [e, finSuccEquiv_apply]
      rw [pderiv_C, map_zero, heC, Polynomial.derivative_C]
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, map_add, map_add, ih₁, ih₂, Polynomial.derivative_add]
    | mul_X p₁ i ih =>
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · have he0 : e (X (0 : Fin 2)) = Polynomial.X := finSuccEquiv_X_zero
        rw [pderiv_mul, pderiv_X_self, mul_one, map_add, map_mul, map_mul, he0, ih,
          Polynomial.derivative_mul, Polynomial.derivative_X, mul_one]
      · have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        have he1 : e (X ((0 : Fin 1).succ)) = Polynomial.C (X (0 : Fin 1)) :=
          finSuccEquiv_X_succ (j := (0 : Fin 1))
        have hpd1 : pderiv (0 : Fin 2) (X ((0 : Fin 1).succ)) = 0 :=
          pderiv_X_of_ne (R := K) (by decide : ((0 : Fin 1).succ : Fin 2) ≠ 0)
        rw [pderiv_mul, hpd1, mul_zero, add_zero, map_mul, map_mul, he1, ih,
          Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero]
  have hep_deg : 0 < (e p).natDegree := by
    by_contra h0
    have hdeg0 : (e p).natDegree = 0 := Nat.eq_zero_of_not_pos h0
    have hderiv0 : Polynomial.derivative (e p) = 0 := Polynomial.derivative_of_natDegree_zero hdeg0
    rw [← he_pderiv p] at hderiv0
    exact hp0 (e.injective (hderiv0.trans (map_zero e).symm))
  have hed_ne : e (pderiv 0 p) ≠ 0 := fun h ↦ hp0 (e.injective (h.trans (map_zero e).symm))
  obtain ⟨j₀, hj₀⟩ := Polynomial.support_nonempty.mpr hed_ne
  let lc_p : K[X] := e1 ((e p).leadingCoeff)
  let c_d : K[X] := e1 ((e (pderiv 0 p)).coeff j₀)
  have hlc_p0 : lc_p ≠ 0 := fun h ↦
    (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hep_deg))
      (e1.injective (h.trans (map_zero e1).symm))
  have hc_d0 : c_d ≠ 0 := fun h ↦
    (Polynomial.mem_support_iff.mp hj₀) (e1.injective (h.trans (map_zero e1).symm))
  let bad : Finset K := (lc_p * c_d).roots.toFinset
  have hinf : Infinite K := Infinite.of_not_fintype fun hfin ↦ by
    have hcard : 0 < @Fintype.card K hfin := (@Fintype.card_pos_iff K hfin).mpr ⟨0⟩
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root
      (∏ x : K, (Polynomial.X - Polynomial.C x) + 1)
      (by
        rw [Polynomial.degree_add_eq_left_of_degree_lt]
        · rw [Polynomial.degree_prod]
          simp only [Polynomial.degree_X_sub_C, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_one]
          exact Nat.cast_ne_zero.mpr hcard.ne'
        · rw [Polynomial.degree_one, Polynomial.degree_prod]
          simp only [Polynomial.degree_X_sub_C, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_one]
          exact WithBot.coe_pos.mpr hcard)
    have hprod0 : ∏ x : K, (r - x) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (sub_self r)
    simp [Polynomial.eval_add, Polynomial.eval_prod, hprod0] at hr
  obtain ⟨y₀, hy₀⟩ := Infinite.exists_notMem_finset bad
  have hprod_eval : (lc_p * c_d).eval y₀ ≠ 0 := by
    intro h0
    apply hy₀
    dsimp only [bad]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (mul_ne_zero hlc_p0 hc_d0)]
    exact h0
  rw [Polynomial.eval_mul, mul_ne_zero_iff] at hprod_eval
  have hev_p_deg : (evalVar1Rank y₀ p).natDegree = (e p).natDegree := by
    apply le_antisymm
    · rw [he_eval]
      exact le_trans Polynomial.natDegree_map_le Polynomial.natDegree_map_le
    · rw [he_eval]
      have hlc_eval : (((e p).map e1.toRingHom).map (Polynomial.evalRingHom y₀)).coeff
          (e p).natDegree = lc_p.eval y₀ := by
        simp only [lc_p, Polynomial.leadingCoeff, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
        rfl
      exact Polynomial.le_natDegree_of_ne_zero (hlc_eval ▸ hprod_eval.1)
  have hev_d_ne : evalVar1Rank y₀ (pderiv 0 p) ≠ 0 := by
    rw [he_eval]
    intro h0
    have hc := congrArg (fun R : K[X] ↦ R.coeff j₀) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coe_evalRingHom,
      Polynomial.coeff_zero] at hc
    exact hprod_eval.2 hc
  have hev_d_lt : (evalVar1Rank y₀ (pderiv 0 p)).natDegree < (evalVar1Rank y₀ p).natDegree := by
    rw [hev_p_deg, he_eval, he_pderiv p]
    have hle1 : (((Polynomial.derivative (e p)).map e1.toRingHom).map
        (Polynomial.evalRingHom y₀)).natDegree ≤ (Polynomial.derivative (e p)).natDegree :=
      le_trans Polynomial.natDegree_map_le Polynomial.natDegree_map_le
    have hderiv_lt : (Polynomial.derivative (e p)).natDegree < (e p).natDegree :=
      Polynomial.natDegree_derivative_lt hep_deg.ne'
    exact lt_of_le_of_lt hle1 hderiv_lt
  have hdvd_ev : b.comp (evalVar1Rank y₀ p) ∣ evalVar1Rank y₀ (pderiv 0 p) := by
    refine ⟨evalVar1Rank y₀ q, ?_⟩
    have h1 := congrArg (evalVar1Rank y₀) hq
    rw [map_mul, ← Polynomial.aeval_algHom_apply] at h1
    rw [h1, Polynomial.comp_eq_sum_left, ← Polynomial.eval₂_eq_sum, ← Polynomial.algebraMap_eq]
    rfl
  have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd_ev hev_d_ne
  rw [Polynomial.natDegree_comp] at hdeg_le
  have hge : (evalVar1Rank y₀ p).natDegree ≤ b.natDegree * (evalVar1Rank y₀ p).natDegree :=
    Nat.le_mul_of_pos_left _ hb_pos
  omega

private lemma not_poly_aeval_dvd_both_pderiv {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {p : MvPolynomial (Fin 2) K} (hp : p ∉ Set.range (C : K → MvPolynomial (Fin 2) K))
    {b : K[X]} (hb_pos : 0 < b.natDegree) :
    ¬ (Polynomial.aeval p b ∣ pderiv 0 p ∧ Polynomial.aeval p b ∣ pderiv 1 p) := by
  rintro ⟨hdvd0, hdvd1⟩
  by_cases hp0 : pderiv 0 p ≠ 0
  · exact not_poly_aeval_dvd_pderiv_zero hp0 hb_pos hdvd0
  · push Not at hp0
    have hp1 : pderiv 1 p ≠ 0 := by
      intro hp1
      apply hp
      rw [← jacobianDeriv_eq_zero_iff]
      refine derivation_fin2_ext ?_ ?_
      · simp [hp1]
      · simp [hp0]
    let swap : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
      MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)
    have hpderiv_swap : pderiv 0 (swap p) = swap (pderiv 1 p) := by
      simpa [swap] using
        MvPolynomial.pderiv_rename (R := K) (Equiv.swap (0 : Fin 2) 1).injective 1 p
    have hsp0 : pderiv 0 (swap p) ≠ 0 := by
      rw [hpderiv_swap]
      exact fun h ↦ hp1 (swap.injective (h.trans (map_zero swap).symm))
    have hdvd_swap : Polynomial.aeval (swap p) b ∣ pderiv 0 (swap p) := by
      rw [hpderiv_swap]
      obtain ⟨q, hq⟩ := hdvd1
      refine ⟨swap q, ?_⟩
      have h1 := congrArg swap hq
      have haev : swap (Polynomial.aeval p b) = Polynomial.aeval (swap p) b :=
        (Polynomial.aeval_algHom_apply swap.toAlgHom p b).symm
      rw [map_mul, haev] at h1
      exact h1
    exact not_poly_aeval_dvd_pderiv_zero hsp0 hb_pos hdvd_swap

end DegreeObstruction

section RankTheorem

/-- Key reduction lemma for Section 3 (`main.tex:409, 412-413`): over an algebraically closed
field $\mathbb{K}$ of characteristic zero, if $p \in \mathbb{K}[x, y] \setminus \mathbb{K}$ is
closed, $f = \theta(p)$ with $\deg \theta \ge 1$, and $S \in C_{W_2(\mathbb{K})}(D_f)$ is
$\mathbb{K}[x, y]$-linearly dependent with $D_p$, then $S = \delta(p) D_p$ for some polynomial
$\delta(t) \in \mathbb{K}[t]$. -/
theorem exists_poly_smul_jacobianDeriv_of_dependent {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] {f p : MvPolynomial (Fin 2) K}
    (hp_notC : p ∉ Set.range (C : K → MvPolynomial (Fin 2) K))
    (hp_closed : IsClosedPolynomial p) {θ : K[X]} (hθ_deg : 1 ≤ θ.natDegree)
    (hf : f = Polynomial.aeval p θ)
    {S : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
    (hS : S ∈ centralizer (jacobianDeriv f))
    (hdep : ∃ g h : MvPolynomial (Fin 2) K,
      (g ≠ 0 ∨ h ≠ 0) ∧ g • jacobianDeriv p + h • S = 0) :
    ∃ δ : K[X], S = Polynomial.aeval p δ • jacobianDeriv p := by
  classical
  let A := MvPolynomial (Fin 2) K
  let R := FractionRing A
  have hDp_ne : jacobianDeriv p ≠ 0 := fun h ↦ hp_notC ((jacobianDeriv_eq_zero_iff p).mp h)
  have hgen : IsGenerativeClosedFor p f := ⟨hp_closed, θ, hf.symm⟩
  have hDp_comm : jacobianDeriv p ∈ centralizer (jacobianDeriv f) :=
    jacobianDeriv_mem_centralizer_of_isGenerativeClosedFor hgen
  obtain ⟨g, h, hgh_ne, hgh_eq⟩ := hdep
  have hh0 : h ≠ 0 := by
    intro hh0
    rw [hh0, zero_smul, add_zero] at hgh_eq
    have hg0 : g = 0 := by
      by_contra hg0
      apply hDp_ne
      refine derivation_fin2_ext ?_ ?_
      · have h0 := congrArg (fun D ↦ D (X 0)) hgh_eq
        simp only [smul_apply, smul_eq_mul, zero_apply] at h0
        exact (mul_eq_zero.mp h0).resolve_left hg0
      · have h1 := congrArg (fun D ↦ D (X 1)) hgh_eq
        simp only [smul_apply, smul_eq_mul, zero_apply] at h1
        exact (mul_eq_zero.mp h1).resolve_left hg0
    rcases hgh_ne with hg' | hh'
    · exact hg' hg0
    · exact hh' hh0
  have hhS_eq : h • S = (-g) • jacobianDeriv p :=
    (eq_neg_of_add_eq_zero_right hgh_eq).trans (neg_smul g _).symm
  -- Deduce `D_p(h) * (-g) = h * D_p(-g)` from `[S, D_f] = 0` and `[D_p, D_f] = 0`.
  have hbrS : ⁅S, jacobianDeriv f⁆ = 0 := (mem_centralizer_iff _ _).mp hS
  have hbrP : ⁅jacobianDeriv p, jacobianDeriv f⁆ = 0 := (mem_centralizer_iff _ _).mp hDp_comm
  have hbr_hS : ⁅h • S, jacobianDeriv f⁆ = -(jacobianDeriv f h • S) := by
    have h1 := commutator_smul_smul S (jacobianDeriv f) h (1 : A)
    rw [one_smul, hbrS, smul_zero, add_zero, Derivation.map_one_eq_zero, mul_zero, zero_smul,
      zero_sub, one_mul] at h1
    exact h1
  have hbr_gP : ⁅(-g) • jacobianDeriv p, jacobianDeriv f⁆ =
      -(jacobianDeriv f (-g) • jacobianDeriv p) := by
    have h1 := commutator_smul_smul (jacobianDeriv p) (jacobianDeriv f) (-g) (1 : A)
    rw [one_smul, hbrP, smul_zero, add_zero, Derivation.map_one_eq_zero, mul_zero, zero_smul,
      zero_sub, one_mul] at h1
    exact h1
  rw [hhS_eq, hbr_gP, neg_inj] at hbr_hS
  have hmul_br : (h * jacobianDeriv f (-g)) • jacobianDeriv p =
      (jacobianDeriv f h * (-g)) • jacobianDeriv p := by
    calc (h * jacobianDeriv f (-g)) • jacobianDeriv p
        = h • (jacobianDeriv f (-g) • jacobianDeriv p) := mul_smul _ _ _
      _ = h • (jacobianDeriv f h • S) := congrArg (fun D ↦ h • D) hbr_hS
      _ = (jacobianDeriv f h * h) • S := by rw [smul_smul, mul_comm h (jacobianDeriv f h)]
      _ = jacobianDeriv f h • (h • S) := mul_smul _ _ _
      _ = (jacobianDeriv f h * (-g)) • jacobianDeriv p := by rw [hhS_eq, smul_smul]
  have hDf_num : jacobianDeriv f h * (-g) = h * jacobianDeriv f (-g) := by
    by_contra hne
    apply hDp_ne
    refine derivation_fin2_ext ?_ ?_
    · have h0 := congrArg (fun D ↦ D (X 0)) hmul_br
      simp only [smul_apply, smul_eq_mul] at h0
      have hmul0 : (jacobianDeriv f h * (-g) - h * jacobianDeriv f (-g)) *
          jacobianDeriv p (X 0) = 0 := by linear_combination -h0
      exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne)
    · have h1 := congrArg (fun D ↦ D (X 1)) hmul_br
      simp only [smul_apply, smul_eq_mul] at h1
      have hmul1 : (jacobianDeriv f h * (-g) - h * jacobianDeriv f (-g)) *
          jacobianDeriv p (X 1) = 0 := by linear_combination -h1
      exact (mul_eq_zero.mp hmul1).resolve_left (sub_ne_zero.mpr hne)
  have hθ'_ne : Polynomial.aeval p (Polynomial.derivative θ) ≠ 0 := by
    have hp_tr := transcendental_of_not_mem_range_C hp_notC
    intro h0
    have hd0 : Polynomial.derivative θ = 0 := by
      by_contra hd0
      exact hp_tr ⟨Polynomial.derivative θ, hd0, h0⟩
    have hcoeff : (Polynomial.derivative θ).coeff (θ.natDegree - 1) =
        θ.coeff θ.natDegree * (θ.natDegree : K) := by
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hθ_deg, Nat.cast_sub hθ_deg,
        Nat.cast_one, sub_add_cancel]
    rw [hd0, Polynomial.coeff_zero] at hcoeff
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hθ_deg)
    have hcast : (θ.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hθ_deg)
    exact mul_ne_zero hlc hcast hcoeff.symm
  have hDf_eq : jacobianDeriv f =
      Polynomial.aeval p (Polynomial.derivative θ) • jacobianDeriv p := by
    rw [hf, jacobianDeriv_aeval]
  rw [hDf_eq] at hDf_num
  simp only [smul_apply, smul_eq_mul] at hDf_num
  have hDp_num : jacobianDeriv p h * (-g) = h * jacobianDeriv p (-g) := by
    apply mul_left_cancel₀ hθ'_ne
    linear_combination hDf_num
  -- Thus `(-g) / h ∈ ker_R(D_p) = K(p)`.
  let hR : R := algebraMap A R h
  let ngR : R := algebraMap A R (-g)
  have hhR0 : hR ≠ 0 := fun h0 ↦ hh0 (IsFractionRing.injective A R (h0.trans (map_zero _).symm))
  let φ : R := ngR / hR
  have hφ_ker : ratJacobianDeriv p φ = 0 := by
    have hleib := (ratJacobianDeriv p).leibniz φ hR
    have hmul1 : φ * hR = ngR := div_mul_cancel₀ ngR hhR0
    rw [hmul1, smul_eq_mul, smul_eq_mul] at hleib
    have hmul2 : hR * algebraMap A R (jacobianDeriv p (-g)) =
        hR * (φ * algebraMap A R (jacobianDeriv p h) + hR * ratJacobianDeriv p φ) := by
      have h := congrArg (fun x : R ↦ hR * x) hleib
      rwa [ratJacobianDeriv_algebraMap, ratJacobianDeriv_algebraMap] at h
    have hnumR : hR * algebraMap A R (jacobianDeriv p (-g)) =
        ngR * algebraMap A R (jacobianDeriv p h) := by
      rw [← map_mul, ← map_mul, ← hDp_num, mul_comm]
    have hzero : (hR * hR) * ratJacobianDeriv p φ = 0 := by
      calc (hR * hR) * ratJacobianDeriv p φ
          = hR * (φ * algebraMap A R (jacobianDeriv p h) + hR * ratJacobianDeriv p φ) -
              (φ * hR) * algebraMap A R (jacobianDeriv p h) := by ring
        _ = hR * algebraMap A R (jacobianDeriv p (-g)) -
              ngR * algebraMap A R (jacobianDeriv p h) := by rw [← hmul2, hmul1]
        _ = 0 := sub_eq_zero.mpr hnumR
    exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero hhR0 hhR0)
  have hφ_rat : φ ∈ ratAdjoin p := (ratJacobianDeriv_ker_eq_adjoin hp_notC hp_closed φ).mp hφ_ker
  rw [ratAdjoin_def, IntermediateField.mem_adjoin_simple_iff] at hφ_rat
  obtain ⟨a, b, hdiv⟩ := hφ_rat
  by_cases hb0 : b = 0
  · rw [hb0, map_zero, div_zero] at hdiv
    have hng0 : -g = 0 := by
      apply IsFractionRing.injective A R
      rw [map_zero]
      exact (div_eq_zero_iff.mp (by simpa [φ, ngR, hR] using hdiv)).resolve_right hhR0
    rw [hng0, zero_smul] at hhS_eq
    refine ⟨0, ?_⟩
    rw [map_zero, zero_smul]
    refine derivation_fin2_ext ?_ ?_
    · have h0 := congrArg (fun D ↦ D (X 0)) hhS_eq
      simp only [smul_apply, smul_eq_mul, zero_apply] at h0 ⊢
      exact (mul_eq_zero.mp h0).resolve_left hh0
    · have h1 := congrArg (fun D ↦ D (X 1)) hhS_eq
      simp only [smul_apply, smul_eq_mul, zero_apply] at h1 ⊢
      exact (mul_eq_zero.mp h1).resolve_left hh0
  let d_gcd : K[X] := EuclideanDomain.gcd a b
  have hd0 : d_gcd ≠ 0 := fun h0 ↦ hb0 (by
    have := EuclideanDomain.gcd_dvd_right a b
    rw [show EuclideanDomain.gcd a b = 0 from h0, zero_dvd_iff] at this
    exact this)
  let a' : K[X] := a / d_gcd
  let b' : K[X] := b / d_gcd
  have ha_eq : a = d_gcd * a' := (EuclideanDomain.mul_div_cancel' hd0
    (EuclideanDomain.gcd_dvd_left a b)).symm
  have hb_eq : b = d_gcd * b' := (EuclideanDomain.mul_div_cancel' hd0
    (EuclideanDomain.gcd_dvd_right a b)).symm
  have hb'0 : b' ≠ 0 := fun h0 ↦ hb0 (by rw [hb_eq, h0, mul_zero])
  have hp_tr : Transcendental K p := transcendental_of_not_mem_range_C hp_notC
  have hpR_tr : Transcendental K (algebraMap A R p) := by
    intro ⟨P, hP0, hPa⟩
    apply hp_tr
    refine ⟨P, hP0, IsFractionRing.injective A R ?_⟩
    rw [map_zero, ← hPa]
    exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K A R) p P).symm
  have hd_ne : Polynomial.aeval (algebraMap A R p) d_gcd ≠ 0 :=
    fun h0 ↦ hpR_tr ⟨d_gcd, hd0, h0⟩
  have hb'_ne : Polynomial.aeval (algebraMap A R p) b' ≠ 0 :=
    fun h0 ↦ hpR_tr ⟨b', hb'0, h0⟩
  have haev : ∀ Q : K[X],
      algebraMap A R (Polynomial.aeval p Q) = Polynomial.aeval (algebraMap A R p) Q :=
    fun Q ↦ (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K A R) p Q).symm
  have hcross_A : (-g) * Polynomial.aeval p b' = h * Polynomial.aeval p a' := by
    apply IsFractionRing.injective A R
    rw [map_mul, map_mul, haev b', haev a']
    have hdiv' : φ =
        Polynomial.aeval (algebraMap A R p) a / Polynomial.aeval (algebraMap A R p) b := hdiv
    rw [ha_eq, hb_eq, map_mul, map_mul, mul_div_mul_left _ _ hd_ne] at hdiv'
    have h1 : φ * Polynomial.aeval (algebraMap A R p) b' =
        Polynomial.aeval (algebraMap A R p) a' := by
      rw [hdiv', div_mul_cancel₀ _ hb'_ne]
    dsimp only [φ, ngR, hR] at h1
    calc algebraMap A R (-g) * Polynomial.aeval (algebraMap A R p) b'
        = (algebraMap A R (-g) / algebraMap A R h * Polynomial.aeval (algebraMap A R p) b') *
            algebraMap A R h := by
          rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hhR0]
      _ = algebraMap A R h * Polynomial.aeval (algebraMap A R p) a' := by rw [h1, mul_comm]
  have hb'S_eq : Polynomial.aeval p b' • S = Polynomial.aeval p a' • jacobianDeriv p := by
    have hmul1 :
        (h * Polynomial.aeval p b') • S = (h * Polynomial.aeval p a') • jacobianDeriv p := by
      calc (h * Polynomial.aeval p b') • S
          = Polynomial.aeval p b' • (h • S) := by rw [mul_comm, mul_smul]
        _ = Polynomial.aeval p b' • ((-g) • jacobianDeriv p) := by rw [hhS_eq]
        _ = ((-g) * Polynomial.aeval p b') • jacobianDeriv p := by rw [← mul_smul, mul_comm]
        _ = (h * Polynomial.aeval p a') • jacobianDeriv p := by rw [hcross_A]
    refine derivation_fin2_ext ?_ ?_
    · have h0 := congrArg (fun D ↦ D (X 0)) hmul1
      simp only [smul_apply, smul_eq_mul] at h0 ⊢
      exact mul_left_cancel₀ hh0 (by linear_combination h0)
    · have h1 := congrArg (fun D ↦ D (X 1)) hmul1
      simp only [smul_apply, smul_eq_mul] at h1 ⊢
      exact mul_left_cancel₀ hh0 (by linear_combination h1)
  obtain ⟨U, V, hUV⟩ : ∃ U V : K[X], U * a' + V * b' = 1 := by
    refine ⟨EuclideanDomain.gcdA a b, EuclideanDomain.gcdB a b, ?_⟩
    have h1 := EuclideanDomain.gcd_eq_gcd_ab a b
    apply mul_left_cancel₀ hd0
    calc d_gcd * (EuclideanDomain.gcdA a b * a' + EuclideanDomain.gcdB a b * b')
        = (d_gcd * a') * EuclideanDomain.gcdA a b +
            (d_gcd * b') * EuclideanDomain.gcdB a b := by ring
      _ = a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b := by rw [← ha_eq, ← hb_eq]
      _ = d_gcd * 1 := by rw [← h1, mul_one]
  have hbez_p : Polynomial.aeval p U * Polynomial.aeval p a' +
      Polynomial.aeval p V * Polynomial.aeval p b' = 1 := by
    have h1 := congrArg (Polynomial.aeval p) hUV
    simpa only [map_add, map_mul, map_one] using h1
  have hb'_deg0 : b'.natDegree = 0 := by
    by_contra hb_pos
    apply not_poly_aeval_dvd_both_pderiv hp_notC (Nat.pos_of_ne_zero hb_pos)
    refine ⟨?_, ?_⟩
    · have h1 := congrArg (fun D ↦ D (X 1)) hb'S_eq
      simp only [smul_apply, smul_eq_mul, jacobianDeriv_X_one] at h1
      refine ⟨Polynomial.aeval p U * S (X 1) + Polynomial.aeval p V * pderiv 0 p, ?_⟩
      calc pderiv 0 p
          = (Polynomial.aeval p U * Polynomial.aeval p a' +
              Polynomial.aeval p V * Polynomial.aeval p b') * pderiv 0 p := by rw [hbez_p, one_mul]
        _ = Polynomial.aeval p U * (Polynomial.aeval p a' * pderiv 0 p) +
              Polynomial.aeval p b' * (Polynomial.aeval p V * pderiv 0 p) := by ring
        _ = Polynomial.aeval p U * (Polynomial.aeval p b' * S (X 1)) +
              Polynomial.aeval p b' * (Polynomial.aeval p V * pderiv 0 p) := by rw [← h1]
        _ = Polynomial.aeval p b' *
              (Polynomial.aeval p U * S (X 1) + Polynomial.aeval p V * pderiv 0 p) := by ring
    · have h0 := congrArg (fun D ↦ D (X 0)) hb'S_eq
      simp only [smul_apply, smul_eq_mul, jacobianDeriv_X_zero] at h0
      refine ⟨-(Polynomial.aeval p U * S (X 0) - Polynomial.aeval p V * pderiv 1 p), ?_⟩
      calc pderiv 1 p
          = (Polynomial.aeval p U * Polynomial.aeval p a' +
              Polynomial.aeval p V * Polynomial.aeval p b') * pderiv 1 p := by rw [hbez_p, one_mul]
        _ = -(Polynomial.aeval p U * (Polynomial.aeval p a' * (-pderiv 1 p))) +
              Polynomial.aeval p b' * (Polynomial.aeval p V * pderiv 1 p) := by ring
        _ = -(Polynomial.aeval p U * (Polynomial.aeval p b' * S (X 0))) +
              Polynomial.aeval p b' * (Polynomial.aeval p V * pderiv 1 p) := by rw [← h0]
        _ = Polynomial.aeval p b' *
              -(Polynomial.aeval p U * S (X 0) - Polynomial.aeval p V * pderiv 1 p) := by ring
  obtain ⟨cb, hcb⟩ := Polynomial.natDegree_eq_zero.mp hb'_deg0
  have hcb0 : cb ≠ 0 := fun h0 ↦ hb'0 (by rw [← hcb, h0, map_zero])
  refine ⟨Polynomial.C cb⁻¹ * a', ?_⟩
  rw [← hcb, Polynomial.aeval_C, MvPolynomial.algebraMap_eq] at hb'S_eq
  rw [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  calc S
      = (1 : A) • S := (one_smul A S).symm
    _ = C (cb⁻¹ * cb) • S := by rw [inv_mul_cancel₀ hcb0, map_one]
    _ = C cb⁻¹ • (C cb • S) := by rw [map_mul, mul_smul]
    _ = C cb⁻¹ • (Polynomial.aeval p a' • jacobianDeriv p) := by rw [hb'S_eq]
    _ = (C cb⁻¹ * Polynomial.aeval p a') • jacobianDeriv p := (mul_smul _ _ _).symm

private lemma neg_mul_smul_add_smul_eq_zero {K : Type*} [CommRing K]
    {g₁ g₂ : MvPolynomial (Fin 2) K}
    {T D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
    (hrel : g₁ • T = g₂ • D) :
    (-g₂) • D + g₁ • T = 0 :=
  Derivation.ext fun a ↦ by
    have ha := congrArg (fun E ↦ E a) hrel
    simp only [add_apply, smul_apply, smul_eq_mul, zero_apply] at ha ⊢
    linear_combination ha

/-- **Section 3 Theorem** (`main.tex:402-404`): over an algebraically closed field $\mathbb{K}$
of characteristic zero, if $f \in \mathbb{K}[x, y] \setminus \mathbb{K}$ is a nonconstant
polynomial and $p \in \mathbb{K}[x, y]$ is a generative closed polynomial for $f$, then the
centralizer $C_{W_2(\mathbb{K})}(D_f)$ is a free module of rank $1$ or $2$ over the subring
$\mathbb{K}[p]$. -/
theorem centralizer_free_and_finrank_eq_one_or_two {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] {f p : MvPolynomial (Fin 2) K}
    (hf : f ∉ Set.range (C : K → MvPolynomial (Fin 2) K))
    (hgen : IsGenerativeClosedFor p f) :
    let _ : Module (Algebra.adjoin K ({p} : Set (MvPolynomial (Fin 2) K)))
        (centralizer (jacobianDeriv f)) :=
      moduleAdjoinCentralizerOfIsGenerativeClosedFor hgen
    Module.Free (Algebra.adjoin K ({p} : Set (MvPolynomial (Fin 2) K)))
        (centralizer (jacobianDeriv f)) ∧
      (Module.finrank (Algebra.adjoin K ({p} : Set (MvPolynomial (Fin 2) K)))
          (centralizer (jacobianDeriv f)) = 1 ∨
        Module.finrank (Algebra.adjoin K ({p} : Set (MvPolynomial (Fin 2) K)))
          (centralizer (jacobianDeriv f)) = 2) := by
  classical
  let _ : Module (Algebra.adjoin K ({p} : Set (MvPolynomial (Fin 2) K)))
      (centralizer (jacobianDeriv f)) :=
    moduleAdjoinCentralizerOfIsGenerativeClosedFor hgen
  let A := MvPolynomial (Fin 2) K
  let Kp := Algebra.adjoin K ({p} : Set A)
  let C_Df := centralizer (jacobianDeriv f)
  have hgen' : IsGenerativeClosedFor p f := hgen
  obtain ⟨hp_closed, θ, hθ⟩ := hgen
  have hp_notC : p ∉ Set.range (C : K → A) := by
    rintro ⟨c, rfl⟩
    apply hf
    have haeval_C : ∀ Q : K[X],
        Polynomial.aeval (C c : A) Q = C (Polynomial.eval c Q) := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add P Q ihP ihQ => simp [map_add, ihP, ihQ]
      | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial, map_mul, map_pow]
    refine ⟨Polynomial.eval c θ, ?_⟩
    rw [← hθ, haeval_C θ]
  have hθ_deg : 1 ≤ θ.natDegree := by
    by_contra h0
    have hdeg0 : θ.natDegree = 0 := by omega
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
    apply hf
    refine ⟨c, ?_⟩
    rw [← hθ, ← hc, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  have hDp_ne : jacobianDeriv p ≠ 0 := fun h ↦ hp_notC ((jacobianDeriv_eq_zero_iff p).mp h)
  have hDp_mem : jacobianDeriv p ∈ C_Df :=
    jacobianDeriv_mem_centralizer_of_isGenerativeClosedFor hgen'
  let eDp : C_Df := ⟨jacobianDeriv p, hDp_mem⟩
  have hDp_tor_free : ∀ q : Kp, q • eDp = 0 → q = 0 := by
    intro q hq
    apply Subtype.ext
    by_contra hq0
    apply hDp_ne
    refine derivation_fin2_ext ?_ ?_
    · have h0 := congrArg (fun D : C_Df ↦ D.1 (X 0)) hq
      change q.1 * jacobianDeriv p (X 0) = 0 at h0
      exact (mul_eq_zero.mp h0).resolve_left hq0
    · have h1 := congrArg (fun D : C_Df ↦ D.1 (X 1)) hq
      change q.1 * jacobianDeriv p (X 1) = 0 at h1
      exact (mul_eq_zero.mp h1).resolve_left hq0
  by_cases hrank1 : ∀ S : C_Df, ∃ g h : A, (g ≠ 0 ∨ h ≠ 0) ∧ g • jacobianDeriv p + h • S.1 = 0
  · -- Case 1: every `S ∈ C_Df` is `K[x, y]`-dependent with `D_p`, so `{D_p}` is a free basis.
    have hspan1 : ⊤ ≤ Submodule.span Kp (Set.range (![eDp] : Fin 1 → C_Df)) := by
      intro S _
      obtain ⟨δ, hδ⟩ := exists_poly_smul_jacobianDeriv_of_dependent hp_notC hp_closed hθ_deg
        hθ.symm S.2 (hrank1 S)
      have hδ_mem : Polynomial.aeval p δ ∈ Kp := by
        dsimp only [Kp]
        rw [Algebra.adjoin_singleton_eq_range_aeval]
        exact ⟨δ, rfl⟩
      have hS_eq : S = (⟨Polynomial.aeval p δ, hδ_mem⟩ : Kp) • eDp := by
        apply Subtype.ext
        exact hδ
      rw [hS_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    have hli1 : LinearIndependent Kp (![eDp] : Fin 1 → C_Df) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_one] at hc
      intro i
      fin_cases i
      exact hDp_tor_free (c 0) hc
    let b1 : Module.Basis (Fin 1) Kp C_Df := Module.Basis.mk hli1 hspan1
    refine ⟨Module.Free.of_basis b1, Or.inl ?_⟩
    rw [Module.finrank_eq_card_basis b1, Fintype.card_fin]
  · -- Case 2: there exists `S ∈ C_Df` `K[x, y]`-independent of `D_p`.
    push Not at hrank1
    obtain ⟨T_ind, hT_ind⟩ := hrank1
    have hker_eq : (jacobianDeriv f).kerSubalgebra = Kp :=
      kerSubalgebra_jacobianDeriv_eq_adjoin hf hgen'
    have hSp_poly : ∀ S : C_Df, ∃ μ : K[X], S.1 p = Polynomial.aeval p μ := by
      intro S
      have hbr : ⁅S.1, jacobianDeriv f⁆ = 0 := (mem_centralizer_iff _ _).mp S.2
      have hp_ker : p ∈ (jacobianDeriv f).kerSubalgebra := by
        rw [hker_eq]; exact Algebra.subset_adjoin rfl
      rw [Derivation.mem_kerSubalgebra_iff] at hp_ker
      have hSp_ker : S.1 p ∈ (jacobianDeriv f).kerSubalgebra := by
        rw [Derivation.mem_kerSubalgebra_iff]
        have h1 := congrArg (fun D ↦ D p) hbr
        simp only [Derivation.commutator_apply, zero_apply, hp_ker, map_zero] at h1
        linear_combination -h1
      rw [hker_eq] at hSp_ker
      dsimp only [Kp] at hSp_ker
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hSp_ker
      obtain ⟨μ, hμ⟩ := hSp_ker
      exact ⟨μ, hμ.symm⟩
    have hT_ind_p : T_ind.1 p ≠ 0 := by
      intro hTp0
      have hTf0 : T_ind.1 f = 0 := by
        rw [← hθ, derivation_aeval, hTp0, mul_zero]
      obtain ⟨g₁, g₂, hg₁0, hrel, _⟩ :=
        exists_mul_jacobianDeriv_eq_of_apply_eq_zero hf T_ind.2 hTf0
      rw [← hθ, jacobianDeriv_aeval, ← mul_smul] at hrel
      exact hT_ind (-(g₂ * Polynomial.aeval p (Polynomial.derivative θ))) g₁
        (Or.inr hg₁0) (neg_mul_smul_add_smul_eq_zero hrel)
    obtain ⟨μ_ind, hμ_ind⟩ := hSp_poly T_ind
    have hμ_ind0 : μ_ind ≠ 0 := fun h0 ↦ hT_ind_p (by rw [hμ_ind, h0, map_zero])
    let DegPred : ℕ → Prop := fun d ↦
      ∃ (T₀ : C_Df) (μ₀ : K[X]), μ₀ ≠ 0 ∧ T₀.1 p = Polynomial.aeval p μ₀ ∧ μ₀.natDegree = d
    have hex_deg : ∃ d, DegPred d := ⟨μ_ind.natDegree, T_ind, μ_ind, hμ_ind0, hμ_ind, rfl⟩
    obtain ⟨T₀, μ₀, hμ₀0, hT₀p, hμ₀_deg⟩ := Nat.find_spec hex_deg
    -- Every `S ∈ C_Df` reduces modulo `T₀` to a `K[p]`-multiple of `D_p`.
    have hspan2 : ⊤ ≤ Submodule.span Kp (Set.range (![eDp, T₀] : Fin 2 → C_Df)) := by
      intro S _
      obtain ⟨μ, hSμ⟩ := hSp_poly S
      have hex_qr : ∃ q : K[X], S.1 p = Polynomial.aeval p (μ₀ * q) := by
        by_cases hμ₀_deg0 : μ₀.natDegree = 0
        · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hμ₀_deg0
          have hc0 : c ≠ 0 := fun h0 ↦ hμ₀0 (by rw [← hc, h0, map_zero])
          refine ⟨Polynomial.C c⁻¹ * μ, ?_⟩
          rw [hSμ, ← hc, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
        · refine ⟨μ / μ₀, ?_⟩
          have hr0 : μ % μ₀ = 0 := by
            by_contra hr0
            have hr_lt : (μ % μ₀).natDegree < μ₀.natDegree :=
              Polynomial.natDegree_mod_lt μ hμ₀_deg0
            let q_mem : Polynomial.aeval p (μ / μ₀) ∈ Kp := by
              dsimp only [Kp]; rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨μ / μ₀, rfl⟩
            let S₁ : C_Df := S - (⟨Polynomial.aeval p (μ / μ₀), q_mem⟩ : Kp) • T₀
            have hS₁p : S₁.1 p = Polynomial.aeval p (μ % μ₀) := by
              change S.1 p - Polynomial.aeval p (μ / μ₀) * T₀.1 p = Polynomial.aeval p (μ % μ₀)
              have hdiv : μ = μ % μ₀ + μ₀ * (μ / μ₀) := (EuclideanDomain.mod_add_div μ μ₀).symm
              calc S.1 p - Polynomial.aeval p (μ / μ₀) * T₀.1 p
                  = Polynomial.aeval p (μ % μ₀ + μ₀ * (μ / μ₀)) -
                      Polynomial.aeval p (μ / μ₀) * Polynomial.aeval p μ₀ := by
                    rw [hSμ, hT₀p, ← hdiv]
                _ = Polynomial.aeval p (μ % μ₀) := by
                    rw [map_add, map_mul]; ring
            exact Nat.find_min hex_deg (hμ₀_deg ▸ hr_lt) ⟨S₁, μ % μ₀, hr0, hS₁p, rfl⟩
          have hdiv : μ % μ₀ + μ₀ * (μ / μ₀) = μ := EuclideanDomain.mod_add_div μ μ₀
          rw [hr0, zero_add] at hdiv
          rw [hSμ, hdiv]
      obtain ⟨q, hq_eq⟩ := hex_qr
      have hq_mem : Polynomial.aeval p q ∈ Kp := by
        dsimp only [Kp]
        rw [Algebra.adjoin_singleton_eq_range_aeval]
        exact ⟨q, rfl⟩
      let S₁ : C_Df := S - (⟨Polynomial.aeval p q, hq_mem⟩ : Kp) • T₀
      have hS₁p : S₁.1 p = 0 := by
        change S.1 p - Polynomial.aeval p q * T₀.1 p = 0
        rw [hq_eq, hT₀p, map_mul]
        ring
      have hS₁f : S₁.1 f = 0 := by
        rw [← hθ, derivation_aeval, hS₁p, mul_zero]
      obtain ⟨g₁, g₂, hg₁0, hrel, _⟩ :=
        exists_mul_jacobianDeriv_eq_of_apply_eq_zero hf S₁.2 hS₁f
      rw [← hθ, jacobianDeriv_aeval, ← mul_smul] at hrel
      have hS₁_dep : ∃ g h : A, (g ≠ 0 ∨ h ≠ 0) ∧ g • jacobianDeriv p + h • S₁.1 = 0 :=
        ⟨-(g₂ * Polynomial.aeval p (Polynomial.derivative θ)), g₁, Or.inr hg₁0,
          neg_mul_smul_add_smul_eq_zero hrel⟩
      obtain ⟨δ, hδ⟩ := exists_poly_smul_jacobianDeriv_of_dependent hp_notC hp_closed hθ_deg
        hθ.symm S₁.2 hS₁_dep
      have hδ_mem : Polynomial.aeval p δ ∈ Kp := by
        dsimp only [Kp]
        rw [Algebra.adjoin_singleton_eq_range_aeval]
        exact ⟨δ, rfl⟩
      have hS_decomp : S = (⟨Polynomial.aeval p δ, hδ_mem⟩ : Kp) • eDp +
          (⟨Polynomial.aeval p q, hq_mem⟩ : Kp) • T₀ := by
        apply Subtype.ext
        have h1 : S₁.1 = Polynomial.aeval p δ • jacobianDeriv p := hδ
        change S.1 - Polynomial.aeval p q • T₀.1 = Polynomial.aeval p δ • jacobianDeriv p at h1
        change S.1 = Polynomial.aeval p δ • jacobianDeriv p + Polynomial.aeval p q • T₀.1
        rw [← h1, sub_add_cancel]
      rw [hS_decomp]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    have hli2 : LinearIndependent Kp (![eDp, T₀] : Fin 2 → C_Df) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_two] at hc
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      have hp_tr := transcendental_of_not_mem_range_C hp_notC
      have hc1_mem := (c 1).2
      change (c 1).1 ∈ Algebra.adjoin K ({p} : Set A) at hc1_mem
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hc1_mem
      obtain ⟨B₁, hB₁⟩ := hc1_mem
      change Polynomial.aeval p B₁ = (c 1).1 at hB₁
      have hcp := congrArg (fun D : C_Df ↦ D.1 p) hc
      change (c 0).1 * jacobianDeriv p p + (c 1).1 * T₀.1 p = 0 at hcp
      rw [jacobianDeriv_self, mul_zero, zero_add, ← hB₁, hT₀p, ← map_mul] at hcp
      have hB₁_prod0 : B₁ * μ₀ = 0 := by
        by_contra h0
        exact hp_tr ⟨B₁ * μ₀, h0, hcp⟩
      have hB₁0 : B₁ = 0 := (mul_eq_zero.mp hB₁_prod0).resolve_right hμ₀0
      have hc1_0 : c 1 = 0 := by
        apply Subtype.ext
        rw [← hB₁, hB₁0, map_zero]
        rfl
      rw [hc1_0, zero_smul, add_zero] at hc
      have hc0_0 : c 0 = 0 := hDp_tor_free (c 0) hc
      intro i
      fin_cases i
      · exact hc0_0
      · exact hc1_0
    let b2 : Module.Basis (Fin 2) Kp C_Df := Module.Basis.mk hli2 hspan2
    refine ⟨Module.Free.of_basis b2, Or.inr ?_⟩
    rw [Module.finrank_eq_card_basis b2, Fintype.card_fin]

/-- Rank-2 witness (`main.tex:396`): for $g(x, y) = x^3(x - 1)y^2$ and any generative closed
polynomial $p$ for $g$, the centralizer $C_{W_2(\mathbb{K})}(D_g)$ is a free
$\mathbb{K}[p]$-module of rank $2$. -/
theorem examplePolyG_centralizer_finrank_eq_two {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] {p : MvPolynomial (Fin 2) K}
    (hgen : IsGenerativeClosedFor p (examplePolyG K)) :
    let _ : Module (Algebra.adjoin K ({p} : Set (MvPolynomial (Fin 2) K)))
        (centralizer (jacobianDeriv (examplePolyG K))) :=
      moduleAdjoinCentralizerOfIsGenerativeClosedFor hgen
    Module.finrank (Algebra.adjoin K ({p} : Set (MvPolynomial (Fin 2) K)))
      (centralizer (jacobianDeriv (examplePolyG K))) = 2 := by
  let _ : Module (Algebra.adjoin K ({p} : Set (MvPolynomial (Fin 2) K)))
      (centralizer (jacobianDeriv (examplePolyG K))) :=
    moduleAdjoinCentralizerOfIsGenerativeClosedFor hgen
  let A := MvPolynomial (Fin 2) K
  let Kp := Algebra.adjoin K ({p} : Set A)
  let C_Dg := centralizer (jacobianDeriv (examplePolyG K))
  have hg_notC : examplePolyG K ∉ Set.range (C : K → A) :=
    examplePolyG_not_mem_range_C K
  obtain ⟨hfree, hrank⟩ := centralizer_free_and_finrank_eq_one_or_two hg_notC hgen
  rcases hrank with h1 | h2
  · exfalso
    have hrank_eq_one : Module.rank Kp C_Dg = 1 :=
      (Cardinal.toNat_eq_iff (n := 1) one_ne_zero).mp h1
    have _ : Module.Finite Kp C_Dg := Module.finite_of_rank_eq_one hrank_eq_one
    obtain ⟨hmem1, hmem2, hli_A⟩ := examplePolyG_centralizer_two_independent K
    let v : Fin 2 → C_Dg :=
      ![⟨jacobianDeriv (examplePolyG K), hmem1⟩,
        ⟨examplePolyF K • jacobianDeriv (examplePolyG K) -
          examplePolyG K • jacobianDeriv (examplePolyF K), hmem2⟩]
    have hli_Kp : LinearIndependent Kp v := by
      rw [Fintype.linearIndependent_iff] at hli_A ⊢
      intro c hc
      have hc' : ∑ i : Fin 2, (c i).1 • (v i).1 = 0 := congrArg Subtype.val hc
      have hci := hli_A (fun i ↦ (c i).1) hc'
      intro i
      exact Subtype.ext (hci i)
    have hle := hli_Kp.fintype_card_le_finrank
    dsimp only [Kp, C_Dg] at hle
    have h1' : Module.finrank (Algebra.adjoin K ({p} : Set (MvPolynomial (Fin 2) K)))
        (centralizer (jacobianDeriv (examplePolyG K))) = 1 := h1
    rw [h1'] at hle
    simp only [Fintype.card_fin] at hle
    omega
  · exact h2

private lemma finSuccEquiv_C_eq {K : Type*} [CommRing K] (a : K) :
    (MvPolynomial.finSuccEquiv K 1) (C a) = Polynomial.C (C a) := by
  simp [finSuccEquiv_apply]

private lemma finSuccEquiv_pderiv_zero {K : Type*} [CommRing K]
    (q : MvPolynomial (Fin 2) K) :
    (MvPolynomial.finSuccEquiv K 1) (pderiv 0 q) =
      Polynomial.derivative ((MvPolynomial.finSuccEquiv K 1) q) := by
  let e := MvPolynomial.finSuccEquiv K 1
  change e (pderiv 0 q) = Polynomial.derivative (e q)
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [pderiv_C, map_zero, finSuccEquiv_C_eq, Polynomial.derivative_C]
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, ih₁, ih₂, Polynomial.derivative_add]
  | mul_X p₁ i ih =>
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · have he0 : e (X (0 : Fin 2)) = Polynomial.X := finSuccEquiv_X_zero
      rw [pderiv_mul, pderiv_X_self, mul_one, map_add, map_mul, map_mul, he0, ih,
        Polynomial.derivative_mul, Polynomial.derivative_X, mul_one]
    · have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      have he1 : e (X ((0 : Fin 1).succ)) = Polynomial.C (X (0 : Fin 1)) :=
        finSuccEquiv_X_succ (j := (0 : Fin 1))
      have hpd1 : pderiv (0 : Fin 2) (X ((0 : Fin 1).succ)) = 0 :=
        pderiv_X_of_ne (R := K) (by decide : ((0 : Fin 1).succ : Fin 2) ≠ 0)
      rw [pderiv_mul, hpd1, mul_zero, add_zero, map_mul, map_mul, he1, ih,
        Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero]

private lemma finSuccEquiv_aeval_eq {K : Type*} [CommRing K]
    (u : MvPolynomial (Fin 2) K) (Q : K[X]) :
    (MvPolynomial.finSuccEquiv K 1) (Polynomial.aeval u Q) =
      (Q.map (algebraMap K (MvPolynomial (Fin 1) K))).comp
        ((MvPolynomial.finSuccEquiv K 1) u) := by
  let e := MvPolynomial.finSuccEquiv K 1
  change e (Polynomial.aeval u Q) = (Q.map (algebraMap K (MvPolynomial (Fin 1) K))).comp (e u)
  induction Q using Polynomial.induction_on' with
  | add Q₁ Q₂ ih₁ ih₂ =>
    simp [map_add, Polynomial.add_comp, ih₁, ih₂]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow, Polynomial.map_monomial,
      Polynomial.monomial_comp]
    rw [MvPolynomial.algebraMap_eq, finSuccEquiv_C_eq, MvPolynomial.algebraMap_eq]

private lemma swapVars_apply_apply {K : Type*} [CommRing K]
    (q : MvPolynomial (Fin 2) K) :
    (MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1))
      ((MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)) q) = q := by
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename]
  have hcomp : (Equiv.swap (0 : Fin 2) 1 ∘ Equiv.swap (0 : Fin 2) 1) = id := by
    ext i; simp
  rw [hcomp, MvPolynomial.rename_id]
  rfl

private lemma swapVars_mem_adjoin_swapVars {K : Type*} [CommRing K]
    {p q : MvPolynomial (Fin 2) K}
    (hq : q ∈ Algebra.adjoin K ({p} : Set (MvPolynomial (Fin 2) K))) :
    (MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)) q ∈
      Algebra.adjoin K
        ({(MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)) p} :
          Set (MvPolynomial (Fin 2) K)) := by
  let swap := MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)
  change swap q ∈ Algebra.adjoin K ({swap p} : Set (MvPolynomial (Fin 2) K))
  induction hq using Algebra.adjoin_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff.mp hy]
    exact Algebra.subset_adjoin rfl
  | algebraMap c =>
    rw [AlgEquiv.commutes]
    exact Subalgebra.algebraMap_mem _ c
  | add a b _ _ ha hb =>
    rw [map_add]
    exact add_mem ha hb
  | mul a b _ _ ha hb =>
    rw [map_mul]
    exact mul_mem ha hb

private lemma exists_isGenerativeClosedFor_of_pderiv_zero_ne_zero {K : Type*} [Field K]
    [IsAlgClosed K] [CharZero K] {f : MvPolynomial (Fin 2) K} (hf0 : pderiv 0 f ≠ 0) :
    ∃ p : MvPolynomial (Fin 2) K, IsGenerativeClosedFor p f := by
  classical
  let A := MvPolynomial (Fin 2) K
  let R := FractionRing A
  let e : A ≃ₐ[K] Polynomial (MvPolynomial (Fin 1) K) := MvPolynomial.finSuccEquiv K 1
  have hef_deg : 0 < (e f).natDegree := by
    by_contra h0
    have hdeg0 : (e f).natDegree = 0 := Nat.eq_zero_of_not_pos h0
    have hderiv0 : Polynomial.derivative (e f) = 0 := Polynomial.derivative_of_natDegree_zero hdeg0
    rw [← finSuccEquiv_pderiv_zero f] at hderiv0
    exact hf0 (e.injective (hderiv0.trans (map_zero e).symm))
  have heq_deg_pos : ∀ q : A, f ∈ Algebra.adjoin K ({q} : Set A) → 0 < (e q).natDegree := by
    intro q hq
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hq
    obtain ⟨Θ, hΘ⟩ := hq
    change Polynomial.aeval q Θ = f at hΘ
    have hdeg : (e f).natDegree = Θ.natDegree * (e q).natDegree := by
      rw [← hΘ, finSuccEquiv_aeval_eq, Polynomial.natDegree_comp,
        Polynomial.natDegree_map_eq_of_injective
          (FaithfulSMul.algebraMap_injective K (MvPolynomial (Fin 1) K))]
    by_contra h0
    have hq0 : (e q).natDegree = 0 := Nat.eq_zero_of_not_pos h0
    rw [hq0, mul_zero] at hdeg
    omega
  let DegGen : ℕ → Prop := fun d ↦
    ∃ p : A, f ∈ Algebra.adjoin K ({p} : Set A) ∧ (e p).natDegree = d
  have hex : ∃ d, DegGen d := ⟨(e f).natDegree, f, Algebra.subset_adjoin rfl, rfl⟩
  obtain ⟨p, hf_in_p, hp_deg⟩ := Nat.find_spec hex
  have hep_pos : 0 < (e p).natDegree := heq_deg_pos p hf_in_p
  have hp_notC : p ∉ Set.range (C : K → A) := by
    rintro ⟨c, rfl⟩
    rw [finSuccEquiv_C_eq c, Polynomial.natDegree_C] at hep_pos
    omega
  have hp_closed : IsClosedPolynomial p := by
    refine ⟨Subtype.val_injective, fun {w} ↦ ⟨fun hw ↦ ?_, ?_⟩⟩
    · rcases hw with ⟨P, hP_monic, hPa⟩
      let Kp := Algebra.adjoin K ({p} : Set A)
      let ιKp : Kp →+* ratAdjoin p :=
        { toFun := fun x ↦ ⟨algebraMap A R x.1, algebraMap_mem_ratAdjoin_of_mem_adjoin x.2⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun x y ↦ Subtype.ext (map_mul _ _ _)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun x y ↦ Subtype.ext (map_add _ _ _) }
      have hφ_alg : IsAlgebraic (ratAdjoin p) (algebraMap A R w) := by
        refine ⟨P.map ιKp, (hP_monic.map ιKp).ne_zero, ?_⟩
        have h1 := congrArg (algebraMap A R) hPa
        rw [map_zero] at h1
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hhom : (algebraMap A R).comp (algebraMap Kp A) =
            (algebraMap (ratAdjoin p) R).comp ιKp :=
          RingHom.ext fun _ ↦ rfl
        rw [← hhom]
        exact (Polynomial.hom_eval₂ P (algebraMap Kp A) (algebraMap A R) w).symm.trans h1
      obtain ⟨u, hp_u, hφ_u, hu_spec⟩ :=
        exists_poly_generator_of_isAlgebraic_ratAdjoin hp_notC hφ_alg
      have hw_u : w ∈ Algebra.adjoin K ({u} : Set A) := hu_spec w hφ_u
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hp_u
      obtain ⟨Q, hQ⟩ := hp_u
      change Polynomial.aeval u Q = p at hQ
      have hQ_pos : 0 < Q.natDegree := by
        by_contra h0
        obtain ⟨cQ, hcQ⟩ := Polynomial.natDegree_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
        rw [← hcQ, Polynomial.aeval_C] at hQ
        exact hp_notC ⟨cQ, hQ⟩
      have hQ0 : Q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hQ_pos
      have hle_u : Algebra.adjoin K ({p} : Set A) ≤ Algebra.adjoin K ({u} : Set A) := by
        rw [Algebra.adjoin_le_iff]
        rintro _ rfl
        rw [Algebra.adjoin_singleton_eq_range_aeval]
        exact ⟨Q, hQ⟩
      have heu_pos : 0 < (e u).natDegree := heq_deg_pos u (hle_u hf_in_p)
      have hp_tot : (e p).natDegree = Q.natDegree * (e u).natDegree := by
        rw [← hQ, finSuccEquiv_aeval_eq, Polynomial.natDegree_comp,
          Polynomial.natDegree_map_eq_of_injective
            (FaithfulSMul.algebraMap_injective K (MvPolynomial (Fin 1) K))]
      have hmin_le : (e p).natDegree ≤ (e u).natDegree := by
        have h1 := Nat.find_min' hex (m := (e u).natDegree) ⟨u, hle_u hf_in_p, rfl⟩
        omega
      have hQ_deg1 : Q.natDegree = 1 := by
        rw [hp_tot] at hmin_le
        have hle1 : Q.natDegree ≤ 1 := by nlinarith
        omega
      have hQ_lin : Q = Polynomial.C (Q.coeff 1) * Polynomial.X + Polynomial.C (Q.coeff 0) :=
        Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hQ_deg1)
      have ha0 : Q.coeff 1 ≠ 0 := by
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr hQ0
        rwa [Polynomial.leadingCoeff, hQ_deg1] at hlc
      have hp_lin : p = C (Q.coeff 1) * u + C (Q.coeff 0) := by
        rw [← hQ, hQ_lin]
        simp [Polynomial.aeval_C, Polynomial.aeval_X]
      have hu_in_Kp : u ∈ Kp := by
        have hu_eq : u = C (Q.coeff 1)⁻¹ * (p - C (Q.coeff 0)) := by
          rw [hp_lin, add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha0, map_one,
            one_mul]
        rw [hu_eq]
        exact mul_mem (Subalgebra.algebraMap_mem Kp _)
          (sub_mem (Algebra.subset_adjoin rfl) (Subalgebra.algebraMap_mem Kp _))
      have hle_Kp : Algebra.adjoin K ({u} : Set A) ≤ Kp := by
        rw [Algebra.adjoin_le_iff]
        rintro _ rfl
        exact hu_in_Kp
      exact ⟨⟨w, hle_Kp hw_u⟩, rfl⟩
    · rintro ⟨⟨y, hy⟩, rfl⟩
      exact isIntegral_algebraMap
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hf_in_p
  obtain ⟨θ, hθ⟩ := hf_in_p
  exact ⟨p, hp_closed, θ, hθ⟩

private lemma isClosedPolynomial_X_zero (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] :
    IsClosedPolynomial (X (0 : Fin 2) : MvPolynomial (Fin 2) K) := by
  let A := MvPolynomial (Fin 2) K
  let R := FractionRing A
  let e : A ≃ₐ[K] Polynomial (MvPolynomial (Fin 1) K) := MvPolynomial.finSuccEquiv K 1
  have hx0_notC : (X (0 : Fin 2) : A) ∉ Set.range (C : K → A) := by
    rintro ⟨c, hc⟩
    have hc0 := congrArg (fun q : A ↦ q.coeff (Finsupp.single 0 1)) hc
    have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
      intro h
      have h0 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
      simp at h0
    simp [coeff_C, hne] at hc0
  refine ⟨Subtype.val_injective, fun {w} ↦ ⟨fun hw ↦ ?_, ?_⟩⟩
  · rcases hw with ⟨P, hP_monic, hPa⟩
    let Kx := Algebra.adjoin K ({(X (0 : Fin 2) : A)} : Set A)
    let ιKx : Kx →+* ratAdjoin (X (0 : Fin 2) : A) :=
      { toFun := fun x ↦ ⟨algebraMap A R x.1, algebraMap_mem_ratAdjoin_of_mem_adjoin x.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y ↦ Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun x y ↦ Subtype.ext (map_add _ _ _) }
    have hφ_alg : IsAlgebraic (ratAdjoin (X (0 : Fin 2) : A)) (algebraMap A R w) := by
      refine ⟨P.map ιKx, (hP_monic.map ιKx).ne_zero, ?_⟩
      have h1 := congrArg (algebraMap A R) hPa
      rw [map_zero] at h1
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hhom : (algebraMap A R).comp (algebraMap Kx A) =
          (algebraMap (ratAdjoin (X (0 : Fin 2) : A)) R).comp ιKx := RingHom.ext fun _ ↦ rfl
      rw [← hhom]
      exact (Polynomial.hom_eval₂ P (algebraMap Kx A) (algebraMap A R) w).symm.trans h1
    obtain ⟨u, hx_u, hφ_u, hu_spec⟩ :=
      exists_poly_generator_of_isAlgebraic_ratAdjoin hx0_notC hφ_alg
    have hw_u : w ∈ Algebra.adjoin K ({u} : Set A) := hu_spec w hφ_u
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx_u
    obtain ⟨Q, hQ⟩ := hx_u
    change Polynomial.aeval u Q = X (0 : Fin 2) at hQ
    have hQ_pos : 0 < Q.natDegree := by
      by_contra h0
      obtain ⟨cQ, hcQ⟩ := Polynomial.natDegree_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
      rw [← hcQ, Polynomial.aeval_C] at hQ
      exact hx0_notC ⟨cQ, hQ⟩
    have hQ0 : Q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hQ_pos
    have hdeg1 : 1 = Q.natDegree * (e u).natDegree := by
      have h1 := congrArg (fun P' : Polynomial (MvPolynomial (Fin 1) K) ↦ P'.natDegree)
        (congrArg e hQ)
      rw [finSuccEquiv_aeval_eq, Polynomial.natDegree_comp,
        Polynomial.natDegree_map_eq_of_injective
          (FaithfulSMul.algebraMap_injective K (MvPolynomial (Fin 1) K)),
        finSuccEquiv_X_zero, Polynomial.natDegree_X] at h1
      exact h1.symm
    have hQ_deg1 : Q.natDegree = 1 := by
      have heu0 : (e u).natDegree ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hdeg1; omega
      have heu_pos : 0 < (e u).natDegree := Nat.pos_of_ne_zero heu0
      have hle1 : Q.natDegree ≤ 1 := by nlinarith
      omega
    have hQ_lin : Q = Polynomial.C (Q.coeff 1) * Polynomial.X + Polynomial.C (Q.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hQ_deg1)
    have ha0 : Q.coeff 1 ≠ 0 := by
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr hQ0
      rwa [Polynomial.leadingCoeff, hQ_deg1] at hlc
    have hx_lin : (X (0 : Fin 2) : A) = C (Q.coeff 1) * u + C (Q.coeff 0) := by
      rw [← hQ, hQ_lin]
      simp [Polynomial.aeval_C, Polynomial.aeval_X]
    have hu_in_Kx : u ∈ Kx := by
      have hu_eq : u = C (Q.coeff 1)⁻¹ * (X (0 : Fin 2) - C (Q.coeff 0)) := by
        rw [hx_lin, add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha0, map_one,
          one_mul]
      rw [hu_eq]
      exact mul_mem (Subalgebra.algebraMap_mem Kx _)
        (sub_mem (Algebra.subset_adjoin rfl) (Subalgebra.algebraMap_mem Kx _))
    have hle_Kx : Algebra.adjoin K ({u} : Set A) ≤ Kx := by
      rw [Algebra.adjoin_le_iff]
      rintro _ rfl
      exact hu_in_Kx
    exact ⟨⟨w, hle_Kx hw_u⟩, rfl⟩
  · rintro ⟨⟨y, hy⟩, rfl⟩
    exact isIntegral_algebraMap

/-- **Existence of Generative Closed Polynomials** (Section 1, `main.tex:151-152`): over an
algebraically closed field $\mathbb{K}$ of characteristic zero, every polynomial
$f \in \mathbb{K}[x, y]$ admits a generative closed polynomial $p \in \mathbb{K}[x, y]$. -/
theorem exists_isGenerativeClosedFor {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (f : MvPolynomial (Fin 2) K) :
    ∃ p : MvPolynomial (Fin 2) K, IsGenerativeClosedFor p f := by
  let A := MvPolynomial (Fin 2) K
  by_cases hfC : f ∈ Set.range (C : K → A)
  · obtain ⟨c, rfl⟩ := hfC
    exact ⟨X (0 : Fin 2), isClosedPolynomial_X_zero K, Polynomial.C c, by simp⟩
  · by_cases hf0 : pderiv 0 f ≠ 0
    · exact exists_isGenerativeClosedFor_of_pderiv_zero_ne_zero hf0
    · push Not at hf0
      have hf1 : pderiv 1 f ≠ 0 := by
        intro hf1
        apply hfC
        rw [← jacobianDeriv_eq_zero_iff]
        exact derivation_fin2_ext (by simp [hf1]) (by simp [hf0])
      let swap : A ≃ₐ[K] A := MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)
      have hsp0 : pderiv 0 (swap f) ≠ 0 := by
        have h1 : pderiv 0 (swap f) = swap (pderiv 1 f) := by
          dsimp only [swap]
          rw [MvPolynomial.renameEquiv_apply, MvPolynomial.renameEquiv_apply]
          exact MvPolynomial.pderiv_rename (Equiv.swap (0 : Fin 2) 1).injective 1 f
        rw [h1]
        exact fun h ↦ hf1 (swap.injective (h.trans (map_zero swap).symm))
      obtain ⟨p', hp'_closed, θ, hθ⟩ := exists_isGenerativeClosedFor_of_pderiv_zero_ne_zero hsp0
      have hp_closed : IsClosedPolynomial (swap p') := by
        refine ⟨Subtype.val_injective, fun {w} ↦ ⟨fun hw ↦ ?_, ?_⟩⟩
        · rcases hw with ⟨P, hP_monic, hPa⟩
          let Kp' := Algebra.adjoin K ({p'} : Set A)
          let Ksp' := Algebra.adjoin K ({swap p'} : Set A)
          let φ_sub : Ksp' →+* Kp' :=
            { toFun := fun x ↦ ⟨swap x.1, by
                have h1 := swapVars_mem_adjoin_swapVars x.2
                rwa [swapVars_apply_apply] at h1⟩
              map_one' := Subtype.ext (map_one _)
              map_mul' := fun a b ↦ Subtype.ext (map_mul _ _ _)
              map_zero' := Subtype.ext (map_zero _)
              map_add' := fun a b ↦ Subtype.ext (map_add _ _ _) }
          have hsw_int : IsIntegral Kp' (swap w) := by
            refine ⟨P.map φ_sub, hP_monic.map φ_sub, ?_⟩
            have h1 := congrArg swap hPa
            rw [map_zero] at h1
            rw [Polynomial.eval₂_map]
            have hhom : swap.toRingHom.comp (algebraMap Ksp' A) =
                (algebraMap Kp' A).comp φ_sub := RingHom.ext fun _ ↦ rfl
            rw [← hhom]
            exact (Polynomial.hom_eval₂ P (algebraMap Ksp' A) swap.toRingHom w).symm.trans h1
          have hicl : IsIntegralClosure Kp' Kp' A := hp'_closed
          obtain ⟨y, hy⟩ :=
            (IsIntegralClosure.isIntegral_iff (R := Kp') (A := Kp') (B := A)).mp hsw_int
          change y.1 = swap w at hy
          have hw_mem : w ∈ Ksp' := by
            have h1 := swapVars_mem_adjoin_swapVars y.2
            rw [hy, swapVars_apply_apply] at h1
            exact h1
          exact ⟨⟨w, hw_mem⟩, rfl⟩
        · rintro ⟨⟨y, hy⟩, rfl⟩
          exact isIntegral_algebraMap
      refine ⟨swap p', hp_closed, θ, ?_⟩
      have haev : swap (Polynomial.aeval p' θ) = Polynomial.aeval (swap p') θ :=
        (Polynomial.aeval_algHom_apply swap.toAlgHom p' θ).symm
      rw [← haev, hθ, swapVars_apply_apply]

end RankTheorem

end Papers.arxiv_2311_04866
