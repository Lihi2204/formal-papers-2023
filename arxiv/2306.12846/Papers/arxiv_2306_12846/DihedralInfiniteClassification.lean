module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongsheng Hu, "Reflection Representations
   of Coxeter Groups and Homology of Coxeter Graphs", arXiv:2306.12846v2,
   https://arxiv.org/abs/2306.12846v2, DOI: https://doi.org/10.1007/s10468-023-10242-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12846.DihedralInfiniteStructure
public import TauCeti.RepresentationTheory.InvariantForm.Hermitian
public import TauCeti.RepresentationTheory.Irreducible

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Classification and Invariant Forms of Infinite Dihedral Representations

This module completes the classification of complex representations of `DihedralGroup 0`,
corresponding to Lemmas 2.7–2.8, 2.10 and Remarks 2.9, 2.11 in Section 2.2 of Hongsheng Hu,
*Reflection Representations of Coxeter Groups and Homology of Coxeter Graphs* (`arXiv:2306.12846`).

We establish:
* `varrhoZ_equiv_iff` and `infDihedral_list_pairwise_nonEquiv`, proving pairwise non-equivalence
  across the list of 1D and 2D indecomposable representations;
* `isIrreducible_infDihedral_iff`, the complete classification of all irreducible complex
  representations of `DihedralGroup 0` without any finite-dimensionality assumption;
* `varrhoZBilinForm`, `varrhoTRBilinForm`, `varrhoRTBilinForm`, their classification theorems, and
  nonexistence of nonzero invariant sesquilinear forms for `varrhoZ z` when `z.im ≠ 0`.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_12846

private lemma isInvariantForm_of_sr_zero_sr_one {k : Type*} [CommSemiring k] {m : ℕ}
    {V : Type*} [AddCommMonoid V] [Module k V]
    {ρ : Representation k (DihedralGroup m) V} {B : LinearMap.BilinForm k V}
    (h0 : ∀ x y : V, B (ρ (.sr 0) x) (ρ (.sr 0) y) = B x y)
    (h1 : ∀ x y : V, B (ρ (.sr 1) x) (ρ (.sr 1) y) = B x y) :
    TauCeti.Representation.IsInvariantForm ρ B := by
  rw [TauCeti.Representation.isInvariantForm_iff]
  intro g
  refine dihedral_closure_induction (fun y => ∀ u v : V, B (ρ y u) (ρ y v) = B u v)
    h0 h1 (by simp) (fun a b ha hb u v => ?_) g
  simp only [map_mul, mul_apply_eq_comp, ha (ρ b u) (ρ b v), hb u v]

/-! ### Pairwise Non-Equivalence -/

private lemma isEmpty_equiv_of_finrank_ne {G V W : Type*} [Monoid G] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V}
    {σ : Representation ℂ G W} (h : Module.finrank ℂ V ≠ Module.finrank ℂ W) :
    IsEmpty (ρ.Equiv σ) :=
  ⟨fun e => h e.toLinearEquiv.finrank_eq⟩

private lemma isEmpty_equiv_oneDim_of_ne {ρ σ : Representation ℂ (DihedralGroup 0) ℂ}
    (g : DihedralGroup 0) (h : ρ g 1 ≠ σ g 1) : IsEmpty (ρ.Equiv σ) := by
  refine ⟨fun e => h ?_⟩
  have h1 := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) 1
  simp only [LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap] at h1
  have he1 : e 1 ≠ 0 := fun hz => one_ne_zero (e.injective (hz.trans e.map_zero.symm))
  have hσ1 : σ g (e 1) = σ g 1 * e 1 := by
    calc σ g (e 1) = σ g (e 1 • (1 : ℂ)) := by simp
      _ = e 1 • σ g 1 := map_smul _ _ _
      _ = σ g 1 * e 1 := by rw [smul_eq_mul, mul_comm]
  have hρe : e (ρ g 1) = ρ g 1 * e 1 := by simpa [smul_eq_mul] using e.map_smul (ρ g 1) 1
  rw [hρe, hσ1] at h1
  exact mul_right_cancel₀ he1 h1

private lemma isEmpty_equiv_of_r_one_trace_ne
    {ρ σ : Representation ℂ (DihedralGroup 0) (Fin 2 → ℂ)}
    (h : LinearMap.trace ℂ (Fin 2 → ℂ) (ρ (.r 1)) ≠
      LinearMap.trace ℂ (Fin 2 → ℂ) (σ (.r 1))) : IsEmpty (ρ.Equiv σ) := by
  refine ⟨fun e => h ?_⟩
  have hconj : e.toLinearEquiv.conj (ρ (.r 1)) = σ (.r 1) := e.conj_apply_self (.r 1)
  have htr := congrArg (LinearMap.trace ℂ (Fin 2 → ℂ)) hconj
  simpa [LinearMap.trace_conj'] using htr

private lemma varrhoZ_r_one_trace (z : ℂ) :
    LinearMap.trace ℂ (Fin 2 → ℂ) (varrhoZ z (.r 1)) = z - 2 := by
  rw [varrhoZ_def, varrhoXY_r_one_trace, ← sq, canonicalSqrt_sq]

private lemma varrhoRT_r_one_trace :
    LinearMap.trace ℂ (Fin 2 → ℂ) (varrhoRT (.r 1)) = -2 := by
  rw [varrhoRT_def, varrhoXY_r_one_trace]; norm_num

private lemma varrhoTR_r_one_trace :
    LinearMap.trace ℂ (Fin 2 → ℂ) (varrhoTR (.r 1)) = -2 := by
  rw [varrhoTR_def, varrhoXY_r_one_trace]; norm_num

private lemma not_exists_signEig_varrhoXY {x y : ℂ} :
    ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ varrhoXY x y (.sr 0) v = -v ∧ varrhoXY x y (.sr 1) v = -v := by
  rintro ⟨v, hv0, h0, h1⟩
  rw [varrhoXY_sr_zero_apply] at h0; rw [varrhoXY_sr_one_apply] at h1
  have hv1 : v 1 = -v 1 := by simpa using congrFun h0 1
  have hv1z : v 1 = 0 := by linear_combination hv1 / 2
  have hv0e : v 0 = -v 0 := by simpa using congrFun h1 0
  have hv0z : v 0 = 0 := by linear_combination hv0e / 2
  exact hv0 (funext_fin_two hv0z hv1z)

private lemma exists_signEig_varrhoExotic :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ varrhoExotic (.sr 0) v = -v ∧ varrhoExotic (.sr 1) v = -v := by
  refine ⟨Pi.single 0 1, single_fin_two_ne_zero 0, ?_, ?_⟩
  · rw [varrhoExotic_sr_zero_apply]; refine funext_fin_two ?_ ?_ <;> simp
  · rw [varrhoExotic_sr_one_apply]; refine funext_fin_two ?_ ?_ <;> simp

private lemma not_exists_signLeftEig_varrhoTR :
    ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ varrhoTR (.sr 0) v = -v ∧ varrhoTR (.sr 1) v = v := by
  rintro ⟨v, hv0, h0, h1⟩
  rw [varrhoTR_def, varrhoXY_sr_zero_apply] at h0
  rw [varrhoTR_def, varrhoXY_sr_one_apply] at h1
  have hv1 : v 1 = -v 1 := by simpa using congrFun h0 1
  have hv1z : v 1 = 0 := by linear_combination hv1 / 2
  have hv01 : v 0 - v 1 = v 1 := by simpa using congrFun h1 1
  have hv0z : v 0 = 0 := by linear_combination hv01 + 2 * hv1z
  exact hv0 (funext_fin_two hv0z hv1z)

private lemma isEmpty_equiv_of_eig_mismatch {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (DihedralGroup 0) V}
    {σ : Representation ℂ (DihedralGroup 0) W} {ε₀ ε₁ : ℂ}
    (hρ : ∃ v : V, v ≠ 0 ∧ ρ (.sr 0) v = ε₀ • v ∧ ρ (.sr 1) v = ε₁ • v)
    (hσ : ¬ ∃ w : W, w ≠ 0 ∧ σ (.sr 0) w = ε₀ • w ∧ σ (.sr 1) w = ε₁ • w) :
    IsEmpty (ρ.Equiv σ) := by
  refine ⟨fun e => hσ ?_⟩
  obtain ⟨v, hv0, h0, h1⟩ := hρ
  refine ⟨e v, fun hz => hv0 (e.injective (hz.trans e.map_zero.symm)), ?_, ?_⟩
  · have hi := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' (.sr 0)) v
    change e (ρ (.sr 0) v) = σ (.sr 0) (e v) at hi; rw [← hi, h0, map_smul]
  · have hi := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' (.sr 1)) v
    change e (ρ (.sr 1) v) = σ (.sr 1) (e v) at hi; rw [← hi, h1, map_smul]

private lemma isEmpty_equiv_exotic_left
    {ρ : Representation ℂ (DihedralGroup 0) (Fin 2 → ℂ)}
    (hρ : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ρ (.sr 0) v = -v ∧ ρ (.sr 1) v = -v) :
    IsEmpty (ρ.Equiv varrhoExotic) :=
  ⟨fun e => (isEmpty_equiv_of_eig_mismatch (ε₀ := -1) (ε₁ := -1)
    (by obtain ⟨v, hv0, h0, h1⟩ := exists_signEig_varrhoExotic
        exact ⟨v, hv0, by simpa using h0, by simpa using h1⟩)
    (by rintro ⟨w, hw0, h0, h1⟩
        exact hρ ⟨w, hw0, by simpa using h0, by simpa using h1⟩)).false e.symm⟩

private lemma isEmpty_equiv_exotic_right
    {σ : Representation ℂ (DihedralGroup 0) (Fin 2 → ℂ)}
    (hσ : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ σ (.sr 0) v = -v ∧ σ (.sr 1) v = -v) :
    IsEmpty (varrhoExotic.Equiv σ) :=
  ⟨fun e => (isEmpty_equiv_exotic_left hσ).false e.symm⟩

/-- Two normalized two-dimensional representations `varrhoZ z₁` and `varrhoZ z₂` are equivalent if
and only if `z₁ = z₂`. -/
theorem varrhoZ_equiv_iff (z₁ z₂ : ℂ) :
    Nonempty ((varrhoZ z₁).Equiv (varrhoZ z₂)) ↔ z₁ = z₂ := by
  constructor
  · rintro ⟨e⟩; by_contra hne
    refine (isEmpty_equiv_of_r_one_trace_ne ?_).false e
    rw [varrhoZ_r_one_trace, varrhoZ_r_one_trace]; intro h; apply hne; linear_combination h
  · rintro rfl; exact ⟨Representation.Equiv.refl _⟩

/-- Pairwise non-equivalence among all representations in the list of 1- and 2-dimensional
indecomposable representations of `DihedralGroup 0`. -/
theorem infDihedral_list_pairwise_nonEquiv :
    (IsEmpty (trivRepInf.Equiv signRepInf) ∧
      IsEmpty (trivRepInf.Equiv signLeftRepInf) ∧
      IsEmpty (trivRepInf.Equiv signRightRepInf) ∧
      IsEmpty (signRepInf.Equiv signLeftRepInf) ∧
      IsEmpty (signRepInf.Equiv signRightRepInf) ∧
      IsEmpty (signLeftRepInf.Equiv signRightRepInf)) ∧
    (∀ (ρ₁ : Representation ℂ (DihedralGroup 0) ℂ),
      ρ₁ = trivRepInf ∨ ρ₁ = signRepInf ∨ ρ₁ = signLeftRepInf ∨ ρ₁ = signRightRepInf →
      IsEmpty (ρ₁.Equiv varrhoRT) ∧ IsEmpty (ρ₁.Equiv varrhoTR) ∧
      IsEmpty (ρ₁.Equiv varrhoExotic) ∧ ∀ z : ℂ, z ≠ 0 → IsEmpty (ρ₁.Equiv (varrhoZ z))) ∧
    (IsEmpty (varrhoRT.Equiv varrhoTR) ∧
      IsEmpty (varrhoRT.Equiv varrhoExotic) ∧
      IsEmpty (varrhoTR.Equiv varrhoExotic)) ∧
    (∀ {z : ℂ}, z ≠ 0 →
      IsEmpty (varrhoRT.Equiv (varrhoZ z)) ∧
      IsEmpty (varrhoTR.Equiv (varrhoZ z)) ∧
      IsEmpty (varrhoExotic.Equiv (varrhoZ z))) ∧
    (∀ {z₁ z₂ : ℂ}, z₁ ≠ z₂ → IsEmpty ((varrhoZ z₁).Equiv (varrhoZ z₂))) := by
  have h12 : Module.finrank ℂ ℂ ≠ Module.finrank ℂ (Fin 2 → ℂ) := by simp [Module.finrank_self]
  refine ⟨⟨isEmpty_equiv_oneDim_of_ne (.sr 0) (by simp; norm_num),
      isEmpty_equiv_oneDim_of_ne (.sr 0) (by simp; norm_num),
      isEmpty_equiv_oneDim_of_ne (.sr 1) (by simp; norm_num),
      isEmpty_equiv_oneDim_of_ne (.sr 1) (by simp; norm_num),
      isEmpty_equiv_oneDim_of_ne (.sr 0) (by simp; norm_num),
      isEmpty_equiv_oneDim_of_ne (.sr 0) (by simp; norm_num)⟩,
    fun _ _ => ⟨isEmpty_equiv_of_finrank_ne h12, isEmpty_equiv_of_finrank_ne h12,
      isEmpty_equiv_of_finrank_ne h12, fun _ _ => isEmpty_equiv_of_finrank_ne h12⟩,
    ⟨isEmpty_equiv_of_eig_mismatch (ε₀ := -1) (ε₁ := 1)
        ⟨Pi.single 0 1, single_fin_two_ne_zero 0,
          by rw [varrhoRT_def, varrhoXY_sr_zero_single_zero, neg_one_smul],
          by rw [varrhoRT_def, varrhoXY_sr_one_single_zero, zero_smul, add_zero, one_smul]⟩
        (by simpa [one_smul, neg_one_smul] using not_exists_signLeftEig_varrhoTR),
      isEmpty_equiv_exotic_left (by simpa [varrhoRT_def] using not_exists_signEig_varrhoXY),
      isEmpty_equiv_exotic_left (by simpa [varrhoTR_def] using not_exists_signEig_varrhoXY)⟩,
    fun hz => ⟨isEmpty_equiv_of_r_one_trace_ne (by
        rw [varrhoRT_r_one_trace, varrhoZ_r_one_trace]; intro h; apply hz; linear_combination -h),
      isEmpty_equiv_of_r_one_trace_ne (by
        rw [varrhoTR_r_one_trace, varrhoZ_r_one_trace]; intro h; apply hz; linear_combination -h),
      isEmpty_equiv_exotic_right (by simpa [varrhoZ_def] using not_exists_signEig_varrhoXY)⟩,
    fun hne => ⟨fun e => hne ((varrhoZ_equiv_iff _ _).mp ⟨e⟩)⟩⟩

/-! ### Complete Classification of Irreducible Representations -/

private lemma exists_root_of_aeval_eq_zero {A : Type*} [Ring A] [Algebra ℂ A]
    (hnd : ∀ x y : A, x * y = 0 → x = 0 ∨ y = 0)
    (hinj : Function.Injective (algebraMap ℂ A))
    (T : A) (p : Polynomial ℂ) (hp : p ≠ 0) (hae : Polynomial.aeval T p = 0) :
    ∃ r : ℂ, T - algebraMap ℂ A r = 0 := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn
      have hc0 : p.coeff 0 ≠ 0 := fun hc => hp (by rw [hpC, hc, map_zero])
      rw [hpC, Polynomial.aeval_C] at hae
      exact False.elim (hc0 (hinj (hae.trans (map_zero _).symm)))
    · have hdeg : p.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hp, hn]; exact Nat.cast_ne_zero.mpr hn0
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hdeg
      obtain ⟨q, hpq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hq0 : q ≠ 0 := fun h0 => hp (by rw [hpq, h0, mul_zero])
      have hqdeg : q.natDegree < n := by
        have hm := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq0
        rw [← hpq, hn, Polynomial.natDegree_X_sub_C] at hm; omega
      have hmul : (T - algebraMap ℂ A r) * Polynomial.aeval T q = 0 := by
        calc (T - algebraMap ℂ A r) * Polynomial.aeval T q
            = Polynomial.aeval T (Polynomial.X - Polynomial.C r) * Polynomial.aeval T q := by
              simp
          _ = Polynomial.aeval T ((Polynomial.X - Polynomial.C r) * q) := by rw [← map_mul]
          _ = 0 := by rw [← hpq, hae]
      rcases hnd _ _ hmul with hT | hqae
      · exact ⟨r, hT⟩
      · exact ih q.natDegree hqdeg q hq0 hqae rfl

private lemma finrank_le_two_of_isIrreducible_infDihedral {V : Type*} [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ (DihedralGroup 0) V} (hρ : ρ.IsIrreducible) :
    Module.finrank ℂ V = 1 ∨ Module.finrank ℂ V = 2 := by
  have hnt : Nontrivial V := hρ.nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let T₀ : Module.End ℂ V := ρ (.r 1) + ρ (.r (-1))
  have hT₀mem : T₀ ∈ ρ.endSubalgebra := by
    rw [Representation.mem_endSubalgebra_iff]
    refine isIntertwiningMap_of_sr_zero_sr_one T₀ ?_ ?_
    · ext v; simp only [T₀, LinearMap.comp_apply, LinearMap.add_apply]
      have h1 : (DihedralGroup.r 1 : DihedralGroup 0) * .sr 0 = .sr 0 * .r (-1) := by
        rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]; simp
      have h2 : (DihedralGroup.r (-1) : DihedralGroup 0) * .sr 0 = .sr 0 * .r 1 := by
        rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]; simp
      have ha : ρ (.r 1) (ρ (.sr 0) v) = ρ (.sr 0) (ρ (.r (-1)) v) := by
        rw [← mul_apply_eq_comp, ← map_mul, h1, map_mul, mul_apply_eq_comp]
      have hb : ρ (.r (-1)) (ρ (.sr 0) v) = ρ (.sr 0) (ρ (.r 1) v) := by
        rw [← mul_apply_eq_comp, ← map_mul, h2, map_mul, mul_apply_eq_comp]
      rw [ha, hb, map_add, add_comm]
    · ext v; simp only [T₀, LinearMap.comp_apply, LinearMap.add_apply]
      have h1 : (DihedralGroup.r 1 : DihedralGroup 0) * .sr 1 = .sr 1 * .r (-1) := by
        rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]; simp
      have h2 : (DihedralGroup.r (-1) : DihedralGroup 0) * .sr 1 = .sr 1 * .r 1 := by
        rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]; simp
      have ha : ρ (.r 1) (ρ (.sr 1) v) = ρ (.sr 1) (ρ (.r (-1)) v) := by
        rw [← mul_apply_eq_comp, ← map_mul, h1, map_mul, mul_apply_eq_comp]
      have hb : ρ (.r (-1)) (ρ (.sr 1) v) = ρ (.sr 1) (ρ (.r 1) v) := by
        rw [← mul_apply_eq_comp, ← map_mul, h2, map_mul, mul_apply_eq_comp]
      rw [ha, hb, map_add, add_comm]
  let T : ρ.endSubalgebra := ⟨T₀, hT₀mem⟩
  have hT_scalar : ∃ c : ℂ, T = algebraMap ℂ ρ.endSubalgebra c := by
    by_contra hnone; push Not at hnone
    have hTne : ∀ c : ℂ, T - algebraMap ℂ ρ.endSubalgebra c ≠ 0 := fun c hc =>
      hnone c (sub_eq_zero.mp hc)
    classical
    have hinv_exists : ∀ x : ρ.endSubalgebra, x ≠ 0 → ∃ y : ρ.endSubalgebra, x * y = 1 :=
      fun x hx => by
        have hbij := Representation.IsIrreducible.bijective_of_mem_endSubring
          (Representation.mem_endSubring_iff.mpr
            (Representation.mem_endSubalgebra_iff.mp x.2)) (fun h => hx (Subtype.ext h))
        let e := LinearEquiv.ofBijective x.1 hbij
        have hemem : e.symm.toLinearMap ∈ ρ.endSubalgebra := by
          rw [Representation.mem_endSubalgebra_iff_apply]; intro g v
          apply hbij.1
          change e (e.symm (ρ g v)) = x.1 (ρ g (e.symm v))
          rw [e.apply_symm_apply, Representation.mem_endSubalgebra_iff_apply.mp x.2 g (e.symm v)]
          change ρ g v = ρ g (e (e.symm v))
          rw [e.apply_symm_apply]
        refine ⟨⟨e.symm.toLinearMap, hemem⟩, Subtype.ext (LinearMap.ext fun v => ?_)⟩
        exact e.apply_symm_apply v
    let invOf : ρ.endSubalgebra → ρ.endSubalgebra := fun x =>
      if hx : x = 0 then 0 else Classical.choose (hinv_exists x hx)
    have hmul_inv : ∀ x : ρ.endSubalgebra, x ≠ 0 → x * invOf x = 1 := fun x hx => by
      dsimp only [invOf]; split_ifs with h
      · exact absurd h hx
      · exact Classical.choose_spec (hinv_exists x hx)
    have hnd : ∀ x y : ρ.endSubalgebra, x * y = 0 → x = 0 ∨ y = 0 := fun x y hxy => by
      by_cases hy : y = 0
      · exact Or.inr hy
      · left; calc x = x * (y * invOf y) := by rw [hmul_inv y hy, mul_one]
          _ = (x * y) * invOf y := by rw [mul_assoc]
          _ = 0 := by rw [hxy, zero_mul]
    have hinj : Function.Injective (algebraMap ℂ ρ.endSubalgebra) :=
      Representation.algebraMap_endSubalgebra_injective ρ
    let u : ℂ → ρ.endSubalgebra := fun c => invOf (T - algebraMap ℂ ρ.endSubalgebra c)
    have hu_li : LinearIndependent ℂ u := by
      rw [linearIndependent_iff']; intro s a ha c₀ hc₀
      by_contra ha0
      set Q : ρ.endSubalgebra := Polynomial.aeval T (∏ d ∈ s, (Polynomial.X - Polynomial.C d))
      let p : Polynomial ℂ :=
        ∑ c ∈ s, Polynomial.C (a c) * ∏ d ∈ s.erase c, (Polynomial.X - Polynomial.C d)
      have hQp : Polynomial.aeval T p = 0 := by
        calc Polynomial.aeval T p
            = ∑ c ∈ s, a c •
                Polynomial.aeval T (∏ d ∈ s.erase c, (Polynomial.X - Polynomial.C d)) := by
              simp [p, map_sum, map_mul, Polynomial.aeval_C, Algebra.smul_def]
          _ = ∑ c ∈ s, a c • (Q * u c) := by
              refine Finset.sum_congr rfl fun c hc => ?_
              have hprod : ∏ d ∈ s, (Polynomial.X - Polynomial.C d) =
                  (∏ d ∈ s.erase c, (Polynomial.X - Polynomial.C d)) *
                    (Polynomial.X - Polynomial.C c) :=
                ((Finset.mul_prod_erase s (fun d => Polynomial.X - Polynomial.C d) hc).symm.trans
                  (mul_comm _ _))
              have hQeq :
                  Q = Polynomial.aeval T (∏ d ∈ s.erase c, (Polynomial.X - Polynomial.C d)) *
                    (T - algebraMap ℂ ρ.endSubalgebra c) := by
                simp [Q, hprod, map_mul]
              rw [hQeq, mul_assoc, hmul_inv _ (hTne c), mul_one]
          _ = Q * ∑ c ∈ s, a c • u c := by
              simp [Finset.mul_sum, Algebra.mul_smul_comm]
          _ = 0 := by rw [ha, mul_zero]
      have hp0 : p ≠ 0 := fun hp => by
        have heval := congrArg (fun q : Polynomial ℂ => q.eval c₀) hp
        have hzero : p.eval c₀ = a c₀ * ∏ d ∈ s.erase c₀, (c₀ - d) := by
          change (Polynomial.evalRingHom c₀) p = _
          rw [map_sum, Finset.sum_eq_single_of_mem c₀ hc₀]
          · simp [Polynomial.evalRingHom, Polynomial.eval_prod]
          · intro c _ hne
            rw [map_mul, map_prod]
            rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hc₀⟩) (by simp), mul_zero]
        rw [Polynomial.eval_zero, hzero] at heval
        rcases mul_eq_zero.mp heval with ha' | hprod
        · exact ha0 ha'
        · obtain ⟨d, hd, hcd⟩ := Finset.prod_eq_zero_iff.mp hprod
          exact (Finset.mem_erase.mp hd).1 (sub_eq_zero.mp hcd).symm
      obtain ⟨r, hr⟩ := exists_root_of_aeval_eq_zero hnd hinj T p hp0 hQp
      exact hTne r hr
    let ev : ρ.endSubalgebra →ₗ[ℂ] V :=
      { toFun := fun f => f.1 v₀
        map_add' := fun f g => rfl
        map_smul' := fun c f => rfl }
    have hev : Function.Injective ev := fun f g hfg => by
      by_contra hne
      have hsub : f.1 - g.1 ≠ 0 := fun h => hne (Subtype.ext (sub_eq_zero.mp h))
      have hbij := Representation.IsIrreducible.bijective_of_mem_endSubring
        (Representation.mem_endSubring_iff.mpr
          (Representation.mem_endSubalgebra_iff.mp (ρ.endSubalgebra.sub_mem f.2 g.2))) hsub
      exact hv₀ (hbij.1 (by simpa [ev, LinearMap.sub_apply, sub_eq_zero] using hfg))
    let R : Subrepresentation ρ :=
      { toSubmodule := Submodule.span ℂ (Set.range fun g : DihedralGroup 0 => ρ g v₀)
        apply_mem_toSubmodule g y hy := by
          refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
            (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
            (fun c _ _ hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) hy
          rintro _ ⟨k, rfl⟩
          rw [← mul_apply_eq_comp, ← map_mul]
          exact Submodule.subset_span ⟨g * k, rfl⟩ }
    have hRbot : R ≠ ⊥ := fun hb => hv₀ <| by
      have hm : v₀ ∈ R.toSubmodule := Submodule.subset_span ⟨1, by simp⟩
      rwa [hb, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hm
    have hRtop : Submodule.span ℂ (Set.range fun g : DihedralGroup 0 => ρ g v₀) = ⊤ :=
      congrArg Subrepresentation.toSubmodule ((hρ.eq_bot_or_eq_top R).resolve_left hRbot)
    have h1 := hu_li.cardinal_lift_le_rank
    have h2 : Module.rank ℂ ρ.endSubalgebra ≤ Module.rank ℂ V := ev.rank_le_of_injective hev
    have hVeq : Module.rank ℂ V =
        Module.rank ℂ (Submodule.span ℂ (Set.range fun g : DihedralGroup 0 => ρ g v₀)) := by
      rw [← rank_top ℂ V, hRtop]
    have h3 := (Cardinal.lift_le.mpr (hVeq.le.trans (rank_span_le _))).trans
      Cardinal.mk_range_le_lift
    have : Countable (ZMod 0) := inferInstanceAs (Countable ℤ)
    have : Countable (DihedralGroup 0) :=
      Function.Injective.countable (DihedralGroup.equivSum (n := 0)).injective
    have h5 : Cardinal.mk (DihedralGroup 0) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    have : Uncountable ℂ := Function.Injective.uncountable Complex.ofReal_injective
    have h6 : Cardinal.aleph0 < Cardinal.mk ℂ := Cardinal.aleph0_lt_mk
    have hle := h1.trans ((Cardinal.lift_le.mpr h2).trans (h3.trans (Cardinal.lift_le.mpr h5)))
    exact not_lt_of_ge hle (Cardinal.lift_lt.mpr h6)
  obtain ⟨c, hc⟩ := hT_scalar
  have hT_apply : ∀ v : V, ρ (.r 1) v + ρ (.r (-1)) v = c • v := fun v => by
    have hv := LinearMap.congr_fun (congrArg Subtype.val hc) v
    simpa [T, T₀, Representation.coe_algebraMap_endSubalgebra_apply] using hv
  let U₀ : Submodule ℂ V := Submodule.span ℂ {v₀, ρ (.r 1) v₀}
  have hU₀_inv : ∀ w ∈ U₀, ρ (.r 1) w ∈ U₀ := fun w hw => by
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hw
    have hr2 : ρ (.r 1) (ρ (.r 1) v₀) = c • ρ (.r 1) v₀ - v₀ := by
      have h := hT_apply (ρ (.r 1) v₀)
      have hinv : ρ (.r (-1)) (ρ (.r 1) v₀) = v₀ := by
        rw [← mul_apply_eq_comp, ← map_mul, DihedralGroup.r_mul_r, neg_add_cancel,
          DihedralGroup.r_zero, map_one, one_apply_eq_self]
      rw [hinv] at h; exact eq_sub_of_add_eq h
    rw [map_add, map_smul, map_smul, hr2]
    exact U₀.add_mem (U₀.smul_mem a (Submodule.subset_span (by simp)))
      (U₀.smul_mem b (U₀.sub_mem (U₀.smul_mem c (Submodule.subset_span (by simp)))
        (Submodule.subset_span (by simp))))
  have : FiniteDimensional ℂ U₀ := Module.Finite.span_of_finite ℂ (Set.toFinite _)
  have : Nontrivial U₀ := ⟨⟨⟨v₀, Submodule.subset_span (by simp)⟩, 0,
    fun h => hv₀ (congrArg Subtype.val h)⟩⟩
  obtain ⟨ξ, hξ⟩ := Module.End.exists_eigenvalue ((ρ (.r 1)).restrict hU₀_inv)
  obtain ⟨⟨w, hwU₀⟩, hw_eig⟩ := hξ.exists_hasEigenvector
  have hw0 : w ≠ 0 := fun h => hw_eig.2 (Subtype.ext h)
  have hrw : ρ (.r 1) w = ξ • w := by
    simpa [LinearMap.restrict_apply] using congrArg Subtype.val hw_eig.apply_eq_smul
  have hξ0 : ξ ≠ 0 := fun h0 => hw0 <| by
    have h1 : ρ (.r (-1)) (ρ (.r 1) w) = w := by
      rw [← mul_apply_eq_comp, ← map_mul, DihedralGroup.r_mul_r, neg_add_cancel,
        DihedralGroup.r_zero, map_one, one_apply_eq_self]
    rw [hrw, h0, zero_smul, map_zero] at h1; exact h1.symm
  have hrw_inv : ρ (.r (-1)) w = ξ⁻¹ • w := by
    calc ρ (.r (-1)) w = ρ (.r (-1)) (ξ⁻¹ • (ξ • w)) := by
          rw [smul_smul, inv_mul_cancel₀ hξ0, one_smul]
      _ = ξ⁻¹ • ρ (.r (-1)) (ρ (.r 1) w) := by rw [map_smul, hrw]
      _ = ξ⁻¹ • w := by
          rw [← mul_apply_eq_comp, ← map_mul, DihedralGroup.r_mul_r, neg_add_cancel,
            DihedralGroup.r_zero, map_one, one_apply_eq_self]
  let S : Subrepresentation ρ :=
    { toSubmodule := Submodule.span ℂ {w, ρ (.sr 0) w}
      apply_mem_toSubmodule g z hz := by
        have hs0 : ρ (.sr 0) (ρ (.sr 0) w) = w := by
          rw [← mul_apply_eq_comp, ← map_mul, DihedralGroup.sr_mul_self, map_one,
            one_apply_eq_self]
        have hrsw : ρ (.r 1) (ρ (.sr 0) w) = ξ⁻¹ • ρ (.sr 0) w := by
          have hrel : (DihedralGroup.r 1 : DihedralGroup 0) * .sr 0 = .sr 0 * .r (-1) := by
            rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]; simp
          rw [← mul_apply_eq_comp, ← map_mul, hrel, map_mul, mul_apply_eq_comp, hrw_inv, map_smul]
        have hs1w : ρ (.sr 1) w = ξ • ρ (.sr 0) w := by
          have hrel : (DihedralGroup.sr 1 : DihedralGroup 0) = .sr 0 * .r 1 := by
            rw [DihedralGroup.sr_mul_r, zero_add]
          rw [hrel, map_mul, mul_apply_eq_comp, hrw, map_smul]
        have hs1sw : ρ (.sr 1) (ρ (.sr 0) w) = ξ⁻¹ • w := by
          have hrel : (DihedralGroup.sr 1 : DihedralGroup 0) = .sr 0 * .r 1 := by
            rw [DihedralGroup.sr_mul_r, zero_add]
          rw [hrel, map_mul, mul_apply_eq_comp, hrsw, map_smul, hs0]
        have hstep : ∀ (k : DihedralGroup 0) (y : V),
            y ∈ Submodule.span ℂ {w, ρ (.sr 0) w} → ρ k y ∈ Submodule.span ℂ {w, ρ (.sr 0) w} :=
          dihedral_closure_induction
            (fun k => ∀ y ∈ Submodule.span ℂ {w, ρ (.sr 0) w},
              ρ k y ∈ Submodule.span ℂ {w, ρ (.sr 0) w})
            (fun y hy => by
              obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
              rw [map_add, map_smul, map_smul, hs0]
              exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span (by simp)))
                (Submodule.smul_mem _ b (Submodule.subset_span (by simp))))
            (fun y hy => by
              obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
              rw [map_add, map_smul, map_smul, hs1w, hs1sw, smul_smul, smul_smul]
              exact Submodule.add_mem _
                (Submodule.smul_mem _ (a * ξ) (Submodule.subset_span (by simp)))
                (Submodule.smul_mem _ (b * ξ⁻¹) (Submodule.subset_span (by simp))))
            (fun y hy => by simpa using hy)
            (fun a₁ a₂ ha1 ha2 y hy => by rw [map_mul, mul_apply_eq_comp]; exact ha1 _ (ha2 y hy))
        exact hstep g z hz }
  have hSbot : S ≠ ⊥ := fun hb => hw0 <| by
    have hm : w ∈ S.toSubmodule := Submodule.subset_span (by simp)
    rwa [hb, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hm
  have hStop : S.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule ((hρ.eq_bot_or_eq_top S).resolve_left hSbot)
  have : FiniteDimensional ℂ S.toSubmodule := Module.Finite.span_of_finite ℂ (Set.toFinite _)
  have : FiniteDimensional ℂ V := Module.Finite.equiv (LinearEquiv.ofTop S.toSubmodule hStop)
  have hle2 : Module.finrank ℂ V ≤ 2 := by
    rw [← finrank_top ℂ V, ← hStop]
    exact (finrank_span_le_ncard _ (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (by simp))
  have hpos : 0 < Module.finrank ℂ V := Module.finrank_pos
  omega

/-- Complete classification of irreducible complex representations of `DihedralGroup 0`
(without finite-dimensionality assumptions): a representation `ρ` is irreducible if and only if
it is equivalent to `trivRepInf`, `signRepInf`, `signLeftRepInf`, `signRightRepInf`, or
`varrhoZ z` with `z ≠ 0` and `z ≠ 4`. -/
theorem isIrreducible_infDihedral_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (DihedralGroup 0) V) :
    ρ.IsIrreducible ↔
      Nonempty (ρ.Equiv trivRepInf) ∨
        Nonempty (ρ.Equiv signRepInf) ∨
        Nonempty (ρ.Equiv signLeftRepInf) ∨
        Nonempty (ρ.Equiv signRightRepInf) ∨
        ∃ z : ℂ, z ≠ 0 ∧ z ≠ 4 ∧ Nonempty (ρ.Equiv (varrhoZ z)) := by
  have irr_of_eqv : ∀ {W : Type} [AddCommGroup W] [Module ℂ W]
      {σ : Representation ℂ (DihedralGroup 0) W},
      σ.IsIrreducible → Nonempty (ρ.Equiv σ) → ρ.IsIrreducible := by
    rintro W _ _ σ hσ ⟨e⟩
    exact Representation.isIrreducible_of_linearEquiv e.symm.toLinearEquiv
      (fun g v => LinearMap.congr_fun (e.symm.toIntertwiningMap.isIntertwining' g) v) hσ
  constructor
  · intro hρ
    have not_irr_of_equiv_sub : ∀ {σ : Representation ℂ (DihedralGroup 0) (Fin 2 → ℂ)}
        (S : Subrepresentation σ) (u : Fin 2 → ℂ), u ≠ 0 →
        S.toSubmodule = Submodule.span ℂ {u} → Nonempty (ρ.Equiv σ) → False := by
      rintro σ S u hu0 hsp ⟨e⟩
      exact not_isIrreducible_of_span_subrep S u hu0 hsp
        (Representation.isIrreducible_of_linearEquiv e.toLinearEquiv
          (fun g v => LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) v) hρ)
    have hdim := finrank_le_two_of_isIrreducible_infDihedral hρ
    rcases infDihedral_indecomposable_finrank_le_two ρ
        (isIndecomposableRep_of_isIrreducible hρ) hdim with
      h | h | h | h | h | h | h | ⟨z, hz0, ⟨e⟩⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact False.elim (not_irr_of_equiv_sub varrhoRTSub (Pi.single 0 1)
        (single_fin_two_ne_zero 0) varrhoRTSub_toSubmodule h)
    · exact False.elim (not_irr_of_equiv_sub varrhoTRSub (Pi.single 1 1)
        (single_fin_two_ne_zero 1) varrhoTRSub_toSubmodule h)
    · exact False.elim (not_irr_of_equiv_sub varrhoExoticSub (Pi.single 0 1)
        (single_fin_two_ne_zero 0) varrhoExoticSub_toSubmodule h)
    · have hirr : (varrhoZ z).IsIrreducible :=
        Representation.isIrreducible_of_linearEquiv e.toLinearEquiv
          (fun g v => LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) v) hρ
      have hsqrt := (canonicalSqrt_ne_zero_iff z).mpr hz0
      have hne4 : z ≠ 4 := by
        have h := (isIrreducible_varrhoXY_iff hsqrt hsqrt).mp hirr
        rwa [← sq, canonicalSqrt_sq] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨z, hz0, hne4, ⟨e⟩⟩)))
  · rintro (h | h | h | h | ⟨z, hz0, hz4, h⟩)
    · exact irr_of_eqv isIrreducible_trivRepInf h
    · exact irr_of_eqv isIrreducible_signRepInf h
    · exact irr_of_eqv isIrreducible_signLeftRepInf h
    · exact irr_of_eqv isIrreducible_signRightRepInf h
    · have hsqrt := (canonicalSqrt_ne_zero_iff z).mpr hz0
      exact irr_of_eqv ((isIrreducible_varrhoXY_iff hsqrt hsqrt).mpr (by
        rwa [← sq, canonicalSqrt_sq])) h

/-! ### Invariant Bilinear and Sesquilinear Forms -/

/-- The canonical `DihedralGroup 0`-invariant symmetric bilinear form on `varrhoZ z`, with Gram
matrix `[[1, -canonicalSqrt z / 2], [-canonicalSqrt z / 2, 1]]` in the standard basis. -/
noncomputable def varrhoZBilinForm (z : ℂ) : LinearMap.BilinForm ℂ (Fin 2 → ℂ) :=
  Matrix.toBilin' (Matrix.of fun i j : Fin 2 =>
    if i = j then (1 : ℂ) else -(canonicalSqrt z / 2))

theorem varrhoZBilinForm_apply (z : ℂ) (x y : Fin 2 → ℂ) :
    varrhoZBilinForm z x y = x 0 * y 0 + x 1 * y 1 -
      (canonicalSqrt z / 2) * (x 0 * y 1 + x 1 * y 0) := by
  simp only [varrhoZBilinForm, Matrix.toBilin'_apply, Fin.sum_univ_two, Matrix.of_apply]
  norm_num; ring

@[simp] theorem varrhoZBilinForm_single_zero_zero (z : ℂ) :
    varrhoZBilinForm z (Pi.single 0 1) (Pi.single 0 1) = 1 := by simp [varrhoZBilinForm_apply]

@[simp] theorem varrhoZBilinForm_single_one_one (z : ℂ) :
    varrhoZBilinForm z (Pi.single 1 1) (Pi.single 1 1) = 1 := by simp [varrhoZBilinForm_apply]

@[simp] theorem varrhoZBilinForm_single_zero_one (z : ℂ) :
    varrhoZBilinForm z (Pi.single 0 1) (Pi.single 1 1) = -(canonicalSqrt z / 2) := by
  simp [varrhoZBilinForm_apply]

@[simp] theorem varrhoZBilinForm_single_one_zero (z : ℂ) :
    varrhoZBilinForm z (Pi.single 1 1) (Pi.single 0 1) = -(canonicalSqrt z / 2) := by
  simp [varrhoZBilinForm_apply]

theorem varrhoZBilinForm_ne_zero (z : ℂ) : varrhoZBilinForm z ≠ 0 := fun h => by
  have h1 : varrhoZBilinForm z (Pi.single 0 1) (Pi.single 0 1) = 0 := by rw [h]; rfl
  simp at h1

theorem varrhoZBilinForm_isSymm (z : ℂ) : (varrhoZBilinForm z).IsSymm :=
  ⟨fun x y => by simp only [varrhoZBilinForm_apply]; ring⟩

theorem isInvariantForm_varrhoZBilinForm (z : ℂ) :
    TauCeti.Representation.IsInvariantForm (varrhoZ z) (varrhoZBilinForm z) := by
  refine isInvariantForm_of_sr_zero_sr_one ?_ ?_
  · intro x y; rw [varrhoZ_def, varrhoXY_sr_zero_apply, varrhoXY_sr_zero_apply]
    simp [varrhoZBilinForm_apply]; ring
  · intro x y; rw [varrhoZ_def, varrhoXY_sr_one_apply, varrhoXY_sr_one_apply]
    simp [varrhoZBilinForm_apply]; ring

/-- The canonical `DihedralGroup 0`-invariant symmetric bilinear form on `varrhoTR`, with Gram
matrix `[[1, 0], [0, 0]]`. -/
def varrhoTRBilinForm : LinearMap.BilinForm ℂ (Fin 2 → ℂ) :=
  Matrix.toBilin' (Matrix.of fun i j : Fin 2 => if i = 0 ∧ j = 0 then (1 : ℂ) else 0)

theorem varrhoTRBilinForm_apply (x y : Fin 2 → ℂ) : varrhoTRBilinForm x y = x 0 * y 0 := by
  simp only [varrhoTRBilinForm, Matrix.toBilin'_apply, Fin.sum_univ_two, Matrix.of_apply]
  norm_num

@[simp] theorem varrhoTRBilinForm_single_zero_zero :
    varrhoTRBilinForm (Pi.single 0 1) (Pi.single 0 1) = 1 := by simp [varrhoTRBilinForm_apply]

@[simp] theorem varrhoTRBilinForm_single_one_one :
    varrhoTRBilinForm (Pi.single 1 1) (Pi.single 1 1) = 0 := by simp [varrhoTRBilinForm_apply]

@[simp] theorem varrhoTRBilinForm_single_zero_one :
    varrhoTRBilinForm (Pi.single 0 1) (Pi.single 1 1) = 0 := by simp [varrhoTRBilinForm_apply]

@[simp] theorem varrhoTRBilinForm_single_one_zero :
    varrhoTRBilinForm (Pi.single 1 1) (Pi.single 0 1) = 0 := by simp [varrhoTRBilinForm_apply]

theorem varrhoTRBilinForm_ne_zero : varrhoTRBilinForm ≠ 0 := fun h => by
  have h1 : varrhoTRBilinForm (Pi.single 0 1) (Pi.single 0 1) = 0 := by rw [h]; rfl
  simp at h1

theorem varrhoTRBilinForm_isSymm : varrhoTRBilinForm.IsSymm :=
  ⟨fun x y => by simp only [varrhoTRBilinForm_apply]; ring⟩

theorem isInvariantForm_varrhoTRBilinForm :
    TauCeti.Representation.IsInvariantForm varrhoTR varrhoTRBilinForm := by
  refine isInvariantForm_of_sr_zero_sr_one ?_ ?_
  · intro x y; rw [varrhoTR_def, varrhoXY_sr_zero_apply, varrhoXY_sr_zero_apply]
    simp [varrhoTRBilinForm_apply]
  · intro x y; rw [varrhoTR_def, varrhoXY_sr_one_apply, varrhoXY_sr_one_apply]
    simp [varrhoTRBilinForm_apply]

/-- The canonical `DihedralGroup 0`-invariant symmetric bilinear form on `varrhoRT`, with Gram
matrix `[[0, 0], [0, 1]]`. -/
def varrhoRTBilinForm : LinearMap.BilinForm ℂ (Fin 2 → ℂ) :=
  Matrix.toBilin' (Matrix.of fun i j : Fin 2 => if i = 1 ∧ j = 1 then (1 : ℂ) else 0)

theorem varrhoRTBilinForm_apply (x y : Fin 2 → ℂ) : varrhoRTBilinForm x y = x 1 * y 1 := by
  simp only [varrhoRTBilinForm, Matrix.toBilin'_apply, Fin.sum_univ_two, Matrix.of_apply]
  norm_num

@[simp] theorem varrhoRTBilinForm_single_zero_zero :
    varrhoRTBilinForm (Pi.single 0 1) (Pi.single 0 1) = 0 := by simp [varrhoRTBilinForm_apply]

@[simp] theorem varrhoRTBilinForm_single_one_one :
    varrhoRTBilinForm (Pi.single 1 1) (Pi.single 1 1) = 1 := by simp [varrhoRTBilinForm_apply]

@[simp] theorem varrhoRTBilinForm_single_zero_one :
    varrhoRTBilinForm (Pi.single 0 1) (Pi.single 1 1) = 0 := by simp [varrhoRTBilinForm_apply]

@[simp] theorem varrhoRTBilinForm_single_one_zero :
    varrhoRTBilinForm (Pi.single 1 1) (Pi.single 0 1) = 0 := by simp [varrhoRTBilinForm_apply]

theorem varrhoRTBilinForm_ne_zero : varrhoRTBilinForm ≠ 0 := fun h => by
  have h1 : varrhoRTBilinForm (Pi.single 1 1) (Pi.single 1 1) = 0 := by rw [h]; rfl
  simp at h1

theorem varrhoRTBilinForm_isSymm : varrhoRTBilinForm.IsSymm :=
  ⟨fun x y => by simp only [varrhoRTBilinForm_apply]; ring⟩

theorem isInvariantForm_varrhoRTBilinForm :
    TauCeti.Representation.IsInvariantForm varrhoRT varrhoRTBilinForm := by
  refine isInvariantForm_of_sr_zero_sr_one ?_ ?_
  · intro x y; rw [varrhoRT_def, varrhoXY_sr_zero_apply, varrhoXY_sr_zero_apply]
    simp [varrhoRTBilinForm_apply]
  · intro x y; rw [varrhoRT_def, varrhoXY_sr_one_apply, varrhoXY_sr_one_apply]
    simp [varrhoRTBilinForm_apply]

private lemma varrhoXY_invariantForm_eqns {x y : ℂ} {B : LinearMap.BilinForm ℂ (Fin 2 → ℂ)}
    (hB : TauCeti.Representation.IsInvariantForm (varrhoXY x y) B) :
    2 * B (Pi.single 0 1) (Pi.single 1 1) = -x * B (Pi.single 0 1) (Pi.single 0 1) ∧
    2 * B (Pi.single 1 1) (Pi.single 0 1) = -x * B (Pi.single 0 1) (Pi.single 0 1) ∧
    2 * B (Pi.single 0 1) (Pi.single 1 1) = -y * B (Pi.single 1 1) (Pi.single 1 1) := by
  have hr01 := hB.apply (.sr 0) (Pi.single 0 1) (Pi.single 1 1)
  have hr10 := hB.apply (.sr 0) (Pi.single 1 1) (Pi.single 0 1)
  have ht01 := hB.apply (.sr 1) (Pi.single 0 1) (Pi.single 1 1)
  simp only [varrhoXY_sr_zero_single_zero, varrhoXY_sr_zero_single_one,
    varrhoXY_sr_one_single_zero, varrhoXY_sr_one_single_one,
    map_neg, map_add, LinearMap.neg_apply, LinearMap.add_apply] at hr01 hr10 ht01
  rw [LinearMap.map_smul, smul_eq_mul] at hr01
  rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul] at hr10 ht01
  exact ⟨by linear_combination -hr01, by linear_combination -hr10, by linear_combination -ht01⟩

/-- Classification of `DihedralGroup 0`-invariant bilinear forms on `varrhoZ z` (`z ≠ 0`). -/
theorem isInvariantForm_varrhoZ_iff {z : ℂ} (hz : z ≠ 0)
    (B : LinearMap.BilinForm ℂ (Fin 2 → ℂ)) :
    TauCeti.Representation.IsInvariantForm (varrhoZ z) B ↔
      ∃ c : ℂ, B = c • varrhoZBilinForm z := by
  constructor
  · intro hB
    have hu0 : canonicalSqrt z ≠ 0 := (canonicalSqrt_ne_zero_iff z).mpr hz
    obtain ⟨h1, h2, h3⟩ := varrhoXY_invariantForm_eqns hB
    have hb01 : B (Pi.single 0 1) (Pi.single 1 1) =
        -(canonicalSqrt z / 2) * B (Pi.single 0 1) (Pi.single 0 1) := by linear_combination h1 / 2
    have hb10 : B (Pi.single 1 1) (Pi.single 0 1) =
        -(canonicalSqrt z / 2) * B (Pi.single 0 1) (Pi.single 0 1) := by linear_combination h2 / 2
    have hb11 : B (Pi.single 1 1) (Pi.single 1 1) = B (Pi.single 0 1) (Pi.single 0 1) := by
      have hu_mul : canonicalSqrt z * B (Pi.single 1 1) (Pi.single 1 1) =
          canonicalSqrt z * B (Pi.single 0 1) (Pi.single 0 1) := by linear_combination h3 - h1
      exact mul_left_cancel₀ hu0 hu_mul
    refine ⟨B (Pi.single 0 1) (Pi.single 0 1), LinearMap.BilinForm.toMatrix'.injective ?_⟩
    refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;>
      · simp only [LinearMap.BilinForm.toMatrix'_apply, LinearMap.smul_apply, smul_eq_mul,
          varrhoZBilinForm_single_zero_zero, varrhoZBilinForm_single_zero_one,
          varrhoZBilinForm_single_one_zero, varrhoZBilinForm_single_one_one, hb01, hb10, hb11]
        ring
  · rintro ⟨c, rfl⟩; exact (isInvariantForm_varrhoZBilinForm z).smul c

/-- Classification of `DihedralGroup 0`-invariant bilinear forms on `varrhoTR`. -/
theorem isInvariantForm_varrhoTR_iff (B : LinearMap.BilinForm ℂ (Fin 2 → ℂ)) :
    TauCeti.Representation.IsInvariantForm varrhoTR B ↔
      ∃ c : ℂ, B = c • varrhoTRBilinForm := by
  constructor
  · intro hB
    obtain ⟨h1, h2, h3⟩ := varrhoXY_invariantForm_eqns hB
    have hb01 : B (Pi.single 0 1) (Pi.single 1 1) = 0 := by linear_combination h1 / 2
    have hb10 : B (Pi.single 1 1) (Pi.single 0 1) = 0 := by linear_combination h2 / 2
    have hb11 : B (Pi.single 1 1) (Pi.single 1 1) = 0 := by linear_combination h3 - 2 * hb01
    refine ⟨B (Pi.single 0 1) (Pi.single 0 1), LinearMap.BilinForm.toMatrix'.injective ?_⟩
    refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;>
      simp [LinearMap.BilinForm.toMatrix'_apply, hb01, hb10, hb11]
  · rintro ⟨c, rfl⟩; exact isInvariantForm_varrhoTRBilinForm.smul c

/-- Classification of `DihedralGroup 0`-invariant bilinear forms on `varrhoRT`. -/
theorem isInvariantForm_varrhoRT_iff (B : LinearMap.BilinForm ℂ (Fin 2 → ℂ)) :
    TauCeti.Representation.IsInvariantForm varrhoRT B ↔
      ∃ c : ℂ, B = c • varrhoRTBilinForm := by
  constructor
  · intro hB
    obtain ⟨h1, h2, h3⟩ := varrhoXY_invariantForm_eqns hB
    have hb01 : B (Pi.single 0 1) (Pi.single 1 1) = 0 := by linear_combination h3 / 2
    have hb00 : B (Pi.single 0 1) (Pi.single 0 1) = 0 := by linear_combination h1 - 2 * hb01
    have hb10 : B (Pi.single 1 1) (Pi.single 0 1) = 0 := by linear_combination (h2 - hb00) / 2
    refine ⟨B (Pi.single 1 1) (Pi.single 1 1), LinearMap.BilinForm.toMatrix'.injective ?_⟩
    refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;>
      simp [LinearMap.BilinForm.toMatrix'_apply, hb00, hb01, hb10]
  · rintro ⟨c, rfl⟩; exact isInvariantForm_varrhoRTBilinForm.smul c

/-- When `z` is nonreal (`z.im ≠ 0`), `varrhoZ z` admits no nonzero `DihedralGroup 0`-invariant
sesquilinear form. -/
theorem not_exists_nonzero_isInvariantSesqForm_varrhoZ_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    ¬ ∃ H : (Fin 2 → ℂ) →ₗ⋆[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ,
      Representation.IsInvariantSesqForm (varrhoZ z) H ∧ H ≠ 0 := by
  rintro ⟨H, hH, hH0⟩
  set u := canonicalSqrt z
  have hz0 : z ≠ 0 := fun h => hz (by simp [h])
  have hu0 : u ≠ 0 := (canonicalSqrt_ne_zero_iff z).mpr hz0
  have hr01 := hH.apply (.sr 0) (Pi.single 0 1) (Pi.single 1 1)
  have hr10 := hH.apply (.sr 0) (Pi.single 1 1) (Pi.single 0 1)
  have ht01 := hH.apply (.sr 1) (Pi.single 0 1) (Pi.single 1 1)
  have ht10 := hH.apply (.sr 1) (Pi.single 1 1) (Pi.single 0 1)
  simp only [varrhoZ_def, varrhoXY_sr_zero_single_zero, varrhoXY_sr_zero_single_one,
    varrhoXY_sr_one_single_zero, varrhoXY_sr_one_single_one,
    map_neg, map_add, LinearMap.neg_apply, LinearMap.add_apply] at hr01 hr10 ht01 ht10
  rw [LinearMap.map_smul, smul_eq_mul] at hr01 ht10
  rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul] at hr10 ht01
  have eq1 : u * H (Pi.single 0 1) (Pi.single 0 1) =
      starRingEnd ℂ u * H (Pi.single 1 1) (Pi.single 1 1) := by
    linear_combination -hr01 + ht01
  have eq2 : starRingEnd ℂ u * H (Pi.single 0 1) (Pi.single 0 1) =
      u * H (Pi.single 1 1) (Pi.single 1 1) := by
    linear_combination -hr10 + ht10
  have hdiff : (u ^ 2 - (starRingEnd ℂ u) ^ 2) * H (Pi.single 0 1) (Pi.single 0 1) = 0 := by
    linear_combination u * eq1 - starRingEnd ℂ u * eq2
  have husq : u ^ 2 - (starRingEnd ℂ u) ^ 2 ≠ 0 := by
    rw [← map_pow, canonicalSqrt_sq]
    intro h
    have hconj : starRingEnd ℂ z = z := (sub_eq_zero.mp h).symm
    exact hz (Complex.conj_eq_iff_im.mp hconj)
  have h00 : H (Pi.single 0 1) (Pi.single 0 1) = 0 := (mul_eq_zero.mp hdiff).resolve_left husq
  have h11 : H (Pi.single 1 1) (Pi.single 1 1) = 0 := by
    rw [h00, mul_zero] at eq2; exact (mul_eq_zero.mp eq2.symm).resolve_left hu0
  have h01 : H (Pi.single 0 1) (Pi.single 1 1) = 0 := by
    linear_combination (-hr01 - u * h00) / 2
  have h10 : H (Pi.single 1 1) (Pi.single 0 1) = 0 := by
    linear_combination (-ht10 - u * h11) / 2
  apply hH0
  apply (LinearMap.toMatrixₛₗ₂' ℂ (σ₁ := starRingEnd ℂ) (σ₂ := RingHom.id ℂ)).injective
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_ <;>
    simp [LinearMap.toMatrixₛₗ₂'_apply, h00, h01, h10, h11]

/-- In particular, `varrhoZ Complex.I` admits no nonzero `DihedralGroup 0`-invariant sesquilinear
form. -/
theorem not_exists_nonzero_isInvariantSesqForm_varrhoZ_I :
    ¬ ∃ H : (Fin 2 → ℂ) →ₗ⋆[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ,
      Representation.IsInvariantSesqForm (varrhoZ Complex.I) H ∧ H ≠ 0 :=
  not_exists_nonzero_isInvariantSesqForm_varrhoZ_of_im_ne_zero (by simp)

end Papers.arxiv_2306_12846
