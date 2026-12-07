module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Dragos Ghioca, Zinovy
   Reichstein, "Linear system of hypersurfaces passing through a Galois orbit",
   arXiv:2310.10361v3, https://arxiv.org/abs/2310.10361v3, DOI:
   https://doi.org/10.1007/s40993-024-00573-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.Basic
public import Papers.arxiv_2310_10361.CombinatorialBounds

import PaperLib.AlgebraicGeometry.LinearSystem.Basic
import PaperLib.FieldTheory.Finite.SubfieldLattice
import PaperLib.RingTheory.MvPolynomial.FrobeniusFactorization
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.FieldTheory.Finite.SepClosedSubfield
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Large Base Field Bound and Reducible Hypersurface Proportions (`arXiv:2310.10361`, §§3, 5)

Formalization of Section 3 (`\label{prop:q>d}` and `\label{prop:sharper-bounds}`) and Section 5
(`\label{lem.t1}`, `\label{lem.t2}`, proof of `\label{prop:sharper-bounds}`) of Shamil Asgarli,
Dragos Ghioca, and Zinovy Reichstein, *Linear system of hypersurfaces passing through a Galois
orbit* (`arXiv:2310.10361`, `hypersurfaces-v8.tex`):

1. **Large base field bound (`\label{prop:q>d}`)**: when $q = |F| > d$ (including $q = 2, d = 1$)
   and $[E : F] = \binom{n + d}{n}$, there exists $P \in \mathbb{P}^n(E)$ avoiding every nonzero
   degree-$d$ homogeneous form over $F$, proved by multiplying all $F$-rational degree-$d$
   hypersurfaces and applying Ore's vanishing bound
   `MvPolynomial.IsHomogeneous.natCard_lt_of_forall_eval_eq_zero`.
2. **Proportion bounds (§5, `\label{lem.t1}`, `\label{lem.t2}`, `\label{prop:sharper-bounds}`)**:
   definitions of $t$ (`Papers.«arxiv-2310.10361».geomReducibleFraction`), $t_1$
   (`Papers.«arxiv-2310.10361».baseReducibleFraction`), and $t_2$
   (`Papers.«arxiv-2310.10361».geomOnlyReducibleFraction`) on $\mathbb{P}_F(V_d)$, the identity
   $t = t_1 + t_2$, the bounds $t_1 \le u_1$ and $t_2 \le u_2$ (via Frobenius-conjugate norm
   factorization over `IntermediateField.frobeniusPow`), and $(d - 1) t q \le 2$.

## Main declarations

* `Papers.«arxiv-2310.10361».exists_point_not_mem_projectiveZeroSet_of_deg_lt_card`:
  `\label{prop:q>d}`.
* `Papers.«arxiv-2310.10361».geomReducibleFraction`,
  `Papers.«arxiv-2310.10361».geomReducibleFraction_def`,
  `Papers.«arxiv-2310.10361».geomReducibleFraction_nonneg`,
  `Papers.«arxiv-2310.10361».baseReducibleFraction`,
  `Papers.«arxiv-2310.10361».baseReducibleFraction_def`,
  `Papers.«arxiv-2310.10361».geomOnlyReducibleFraction`,
  `Papers.«arxiv-2310.10361».geomOnlyReducibleFraction_def`,
  `Papers.«arxiv-2310.10361».geomReducibleFraction_eq_add`.
* `Papers.«arxiv-2310.10361».baseReducibleFraction_le_combU1`,
  `Papers.«arxiv-2310.10361».lem_t1_a`, `Papers.«arxiv-2310.10361».lem_t1_b`.
* `Papers.«arxiv-2310.10361».geomOnlyReducibleFraction_le_combU2`,
  `Papers.«arxiv-2310.10361».lem_t2`, `Papers.«arxiv-2310.10361».prop_sharper_bounds`.

## Source correspondence

`hypersurfaces-v8.tex`:
* `\label{prop:q>d}` (lines 266–281):
  `Papers.«arxiv-2310.10361».exists_point_not_mem_projectiveZeroSet_of_deg_lt_card`.
* `\eqref{e.t}` (lines 593–603):
  `Papers.«arxiv-2310.10361».geomReducibleFraction_eq_add`.
* `\label{lem.t1}` (lines 605–619):
  `Papers.«arxiv-2310.10361».baseReducibleFraction_le_combU1`,
  `Papers.«arxiv-2310.10361».lem_t1_a`, `Papers.«arxiv-2310.10361».lem_t1_b`.
* `\label{lem.t2}` (lines 623–634):
  `Papers.«arxiv-2310.10361».geomOnlyReducibleFraction_le_combU2`,
  `Papers.«arxiv-2310.10361».lem_t2`.
* `\label{prop:sharper-bounds}` (lines 316–324, 639–652):
  `Papers.«arxiv-2310.10361».prop_sharper_bounds`.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2310_10361

open MvPolynomial

/-! ### 1. Large base field bound (`prop:q>d`) -/

section LargeBaseField

private theorem mul_geom_sum_nat_eq {q : ℕ} (hq : 0 < q) (m : ℕ) :
    (q - 1) * ∑ j ∈ Finset.range m, q ^ j = q ^ m - 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.sub_mul, one_mul, pow_succ']
    have hpow := Nat.one_le_pow k q hq
    have hmul := Nat.le_mul_of_pos_left (q ^ k) hq
    omega

private theorem natCard_sigma_eq_sum {α : Type*} {β : α → Type*} [Fintype α]
    (hβ : ∀ a, Finite (β a)) :
    Nat.card (Σ a, β a) = ∑ a : α, Nat.card (β a) := by
  have : ∀ a, Fintype (β a) := fun a ↦ Fintype.ofFinite (β a)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [Fintype.card_eq_nat_card]

private theorem natCard_projectivization_homogeneousSubmodule (F : Type*) [Field F] [Finite F]
    (n d : ℕ) :
    Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F d)) =
      ∑ j ∈ Finset.range ((n + d).choose n), Nat.card F ^ j :=
  Projectivization.card_of_finrank F _ (finrank_homogeneousSubmodule_fin_succ F n d)

private theorem natCard_field_eq_pow_finrank {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] [Finite E] {m : ℕ} (hE : Module.finrank F E = m) :
    Nat.card E = Fintype.card F ^ m := by
  have : Fintype E := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), hE]

private theorem isHomogeneous_prod_finset_rep {F : Type*} [Field F] {n d : ℕ}
    (s : Finset (ℙ F (homogeneousSubmodule (Fin (n + 1)) F d))) :
    (∏ p ∈ s, (p.rep : MvPolynomial (Fin (n + 1)) F)).IsHomogeneous (s.card * d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomogeneous_one (Fin (n + 1)) F
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      show (t.card + 1) * d = d + t.card * d by ring]
    exact a.rep.2.mul ih

private theorem exists_projectivization_rep_mem_projectiveZeroSet {F E : Type*} [Field F]
    [Field E] [Algebra F E] {n d : ℕ} {f : MvPolynomial (Fin (n + 1)) F}
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) {P : ℙ E (Fin (n + 1) → E)}
    (hP : P ∈ f.projectiveZeroSet E) :
    ∃ p : ℙ F (homogeneousSubmodule (Fin (n + 1)) F d),
      P ∈ (p.rep : MvPolynomial (Fin (n + 1)) F).projectiveZeroSet E := by
  let fV : homogeneousSubmodule (Fin (n + 1)) F d := ⟨f, (mem_homogeneousSubmodule d f).mpr hf⟩
  have hfV0 : fV ≠ 0 := fun h ↦ hf0 (congrArg Subtype.val h)
  let p : ℙ F (homogeneousSubmodule (Fin (n + 1)) F d) := Projectivization.mk F fV hfV0
  refine ⟨p, ?_⟩
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep F fV hfV0
  have hrep : (p.rep : MvPolynomial (Fin (n + 1)) F) = C (c : F) * f := by
    simpa [fV, p, Units.smul_def, smul_eq_C_mul] using congrArg Subtype.val hc.symm
  rw [p.rep.2.mem_projectiveZeroSet_iff_aeval_rep, hrep, map_mul,
    (hf.mem_projectiveZeroSet_iff_aeval_rep P).mp hP, mul_zero]

private theorem exists_point_avoid_of_deg_zero {F E : Type*} [Field F] [Field E] [Algebra F E]
    (n : ℕ) :
    ∃ P : ℙ E (Fin (n + 1) → E),
      ∀ f : MvPolynomial (Fin (n + 1)) F, f.IsHomogeneous 0 → f ≠ 0 →
        P ∉ f.projectiveZeroSet E := by
  let v₀ : Fin (n + 1) → E := fun _ ↦ 1
  have hv₀ : v₀ ≠ 0 := fun h0 ↦ one_ne_zero (congr_fun h0 0)
  refine ⟨Projectivization.mk E v₀ hv₀, fun f hf hf0 hmem ↦ ?_⟩
  have hfc : f = C (f.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (hf.totalDegree hf0)
  have hc0 : f.coeff 0 ≠ 0 := fun h0 ↦ hf0 (by rw [hfc, h0, map_zero])
  rw [hfc, projectiveZeroSet_C_of_ne_zero E ((map_ne_zero _).mpr hc0)] at hmem
  exact hmem

/-- Over finite fields $F$ and $E$ with $[E : F] = \binom{n + d}{n}$ and $d < |F|$, there exists
a point $P \in \mathbb{P}^n(E)$ lying on no degree-$d$ hypersurface defined over $F$. -/
theorem exists_point_not_mem_projectiveZeroSet_of_deg_lt_card
    {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] [Finite E]
    {n d : ℕ} (hE : Module.finrank F E = (n + d).choose n) (hdq : d < Fintype.card F) :
    ∃ P : ℙ E (Fin (n + 1) → E),
      ∀ f : MvPolynomial (Fin (n + 1)) F, f.IsHomogeneous d → f ≠ 0 →
        P ∉ f.projectiveZeroSet E := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · exact exists_point_avoid_of_deg_zero n
  by_contra! hcov
  let V := homogeneousSubmodule (Fin (n + 1)) F d
  have hFiniteV : Finite ↥V := Module.finite_of_finite F
  have hFintypePV : Fintype (ℙ F V) := Fintype.ofFinite (ℙ F V)
  let H : MvPolynomial (Fin (n + 1)) F :=
    ∏ p : ℙ F V, (p.rep : MvPolynomial (Fin (n + 1)) F)
  have hH_ne : H ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ h0 ↦ p.rep_ne_zero (Subtype.ext h0)
  have hH_hom : H.IsHomogeneous ((Finset.univ : Finset (ℙ F V)).card * d) :=
    isHomogeneous_prod_finset_rep Finset.univ
  have hm_pos : 0 < (n + d).choose n := Nat.choose_pos (Nat.le_add_right n d)
  have hcardPV : (Finset.univ : Finset (ℙ F V)).card =
      ∑ j ∈ Finset.range ((n + d).choose n), Fintype.card F ^ j := by
    rw [Finset.card_univ, Fintype.card_eq_nat_card,
      natCard_projectivization_homogeneousSubmodule, Nat.card_eq_fintype_card]
  have hcardPV_pos : 0 < (Finset.univ : Finset (ℙ F V)).card := by
    rw [hcardPV]
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨0, Finset.mem_range.mpr hm_pos, by simp⟩
  let HE : MvPolynomial (Fin (n + 1)) E := H.map (algebraMap F E)
  have hHE_ne : HE ≠ 0 := fun h0 ↦
    hH_ne (map_injective _ (algebraMap F E).injective (by simpa [HE] using h0))
  have hHE_hom : HE.IsHomogeneous ((Finset.univ : Finset (ℙ F V)).card * d) :=
    hH_hom.map (algebraMap F E)
  have hHE_van : ∀ v : Fin (n + 1) → E, eval v HE = 0 := by
    intro v
    by_cases hv : v = 0
    · subst hv
      simpa [eval_zero] using hHE_hom.constantCoeff_eq_zero (Nat.mul_pos hcardPV_pos hd_pos).ne'
    · obtain ⟨f, hf_hom, hf0, hf_mem⟩ := hcov (Projectivization.mk E v hv)
      obtain ⟨p, hp_mem⟩ := exists_projectivization_rep_mem_projectiveZeroSet hf_hom hf0 hf_mem
      have hp_eval : eval v ((p.rep : MvPolynomial (Fin (n + 1)) F).map (algebraMap F E)) = 0 := by
        simpa [aeval_def, eval_map] using ((p.rep.2).mem_projectiveZeroSet_mk_iff hv).mp hp_mem
      obtain ⟨Q, hQ⟩ := Finset.dvd_prod_of_mem
        (fun q : ℙ F V ↦ (q.rep : MvPolynomial (Fin (n + 1)) F)) (Finset.mem_univ p)
      have hHE_eq : HE =
          ((p.rep : MvPolynomial (Fin (n + 1)) F).map (algebraMap F E)) *
            (Q.map (algebraMap F E)) := by
        dsimp only [HE, H]; rw [hQ, map_mul]
      rw [hHE_eq, map_mul, hp_eval, zero_mul]
  have hlt := hHE_hom.natCard_lt_of_forall_eval_eq_zero hHE_ne hHE_van
  rw [natCard_field_eq_pow_finrank hE] at hlt
  have hle : (Finset.univ : Finset (ℙ F V)).card * d ≤ Fintype.card F ^ ((n + d).choose n) - 1 := by
    calc
      (Finset.univ : Finset (ℙ F V)).card * d
          ≤ (Finset.univ : Finset (ℙ F V)).card * (Fintype.card F - 1) :=
            Nat.mul_le_mul_left _ (Nat.le_pred_of_lt hdq)
      _ = (Fintype.card F - 1) * ∑ j ∈ Finset.range ((n + d).choose n), Fintype.card F ^ j := by
            rw [hcardPV, mul_comm]
      _ = Fintype.card F ^ ((n + d).choose n) - 1 := mul_geom_sum_nat_eq Fintype.card_pos _
  have hpow_pos : 1 ≤ Fintype.card F ^ ((n + d).choose n) :=
    Nat.one_le_pow _ _ Fintype.card_pos
  omega

end LargeBaseField

/-! ### 2. Proportion bounds for geometrically reducible hypersurfaces (§5) -/

section Fractions

/-- The fraction $t$ of degree-$d$ hypersurfaces in $\mathbb{P}^n$ over $F$ that are not
geometrically irreducible. -/
noncomputable def geomReducibleFraction (F : Type*) [Field F] (n d : ℕ) : ℝ :=
  (Nat.card {p : ℙ F (homogeneousSubmodule (Fin (n + 1)) F d) //
      ¬ (p.rep : MvPolynomial (Fin (n + 1)) F).IsAbsolutelyIrreducible} : ℝ) /
    (Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F d)) : ℝ)

/-- Defining formula for `geomReducibleFraction`. -/
theorem geomReducibleFraction_def (F : Type*) [Field F] (n d : ℕ) :
    geomReducibleFraction F n d =
      (Nat.card {p : ℙ F (homogeneousSubmodule (Fin (n + 1)) F d) //
          ¬ (p.rep : MvPolynomial (Fin (n + 1)) F).IsAbsolutelyIrreducible} : ℝ) /
        (Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F d)) : ℝ) := rfl

/-- Nonnegativity of `geomReducibleFraction`. -/
theorem geomReducibleFraction_nonneg (F : Type*) [Field F] (n d : ℕ) :
    0 ≤ geomReducibleFraction F n d := by
  rw [geomReducibleFraction_def]; positivity

/-- The fraction $t_1$ of degree-$d$ hypersurfaces in $\mathbb{P}^n$ over $F$ that are reducible
over $F$. -/
noncomputable def baseReducibleFraction (F : Type*) [Field F] (n d : ℕ) : ℝ :=
  (Nat.card {p : ℙ F (homogeneousSubmodule (Fin (n + 1)) F d) //
      ¬ Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F)} : ℝ) /
    (Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F d)) : ℝ)

/-- Defining formula for `baseReducibleFraction`. -/
theorem baseReducibleFraction_def (F : Type*) [Field F] (n d : ℕ) :
    baseReducibleFraction F n d =
      (Nat.card {p : ℙ F (homogeneousSubmodule (Fin (n + 1)) F d) //
          ¬ Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F)} : ℝ) /
        (Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F d)) : ℝ) := rfl

/-- The fraction $t_2$ of degree-$d$ hypersurfaces in $\mathbb{P}^n$ over $F$ that are irreducible
over $F$ yet not geometrically irreducible. -/
noncomputable def geomOnlyReducibleFraction (F : Type*) [Field F] (n d : ℕ) : ℝ :=
  (Nat.card {p : ℙ F (homogeneousSubmodule (Fin (n + 1)) F d) //
      Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F) ∧
        ¬ (p.rep : MvPolynomial (Fin (n + 1)) F).IsAbsolutelyIrreducible} : ℝ) /
    (Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F d)) : ℝ)

/-- Defining formula for `geomOnlyReducibleFraction`. -/
theorem geomOnlyReducibleFraction_def (F : Type*) [Field F] (n d : ℕ) :
    geomOnlyReducibleFraction F n d =
      (Nat.card {p : ℙ F (homogeneousSubmodule (Fin (n + 1)) F d) //
          Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F) ∧
            ¬ (p.rep : MvPolynomial (Fin (n + 1)) F).IsAbsolutelyIrreducible} : ℝ) /
        (Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F d)) : ℝ) := rfl

/-- Additive decomposition $t = t_1 + t_2$ over any finite field $F$. -/
theorem geomReducibleFraction_eq_add (F : Type*) [Field F] [Finite F] (n d : ℕ) :
    geomReducibleFraction F n d =
      baseReducibleFraction F n d + geomOnlyReducibleFraction F n d := by
  classical
  let V := homogeneousSubmodule (Fin (n + 1)) F d
  have hFiniteV : Finite ↥V := Module.finite_of_finite F
  let eSplit :
      {p : ℙ F V // ¬ (p.rep : MvPolynomial (Fin (n + 1)) F).IsAbsolutelyIrreducible} ≃
        {p : ℙ F V // ¬ Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F)} ⊕
          {p : ℙ F V // Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F) ∧
            ¬ (p.rep : MvPolynomial (Fin (n + 1)) F).IsAbsolutelyIrreducible} :=
    { toFun := fun p ↦
        if hirr : Irreducible (p.1.rep : MvPolynomial (Fin (n + 1)) F) then
          Sum.inr ⟨p.1, hirr, p.2⟩
        else Sum.inl ⟨p.1, hirr⟩
      invFun := Sum.elim (fun p ↦ ⟨p.1, fun habs ↦ p.2 habs.irreducible⟩) (fun p ↦ ⟨p.1, p.2.2⟩)
      left_inv := fun p ↦ by dsimp only; split_ifs <;> rfl
      right_inv := by rintro (p | p) <;> dsimp only <;> [simp [p.2]; simp [p.2.1]] }
  have hcard :
      Nat.card {p : ℙ F V // ¬ (p.rep : MvPolynomial (Fin (n + 1)) F).IsAbsolutelyIrreducible} =
        Nat.card {p : ℙ F V // ¬ Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F)} +
          Nat.card {p : ℙ F V // Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F) ∧
            ¬ (p.rep : MvPolynomial (Fin (n + 1)) F).IsAbsolutelyIrreducible} := by
    rw [Nat.card_congr eSplit, Nat.card_sum]
  rw [geomReducibleFraction_def, baseReducibleFraction_def, geomOnlyReducibleFraction_def,
    ← add_div]
  congr 1
  exact_mod_cast hcard

end Fractions

section BoundsT1

private theorem natCard_projectivization_homogeneous_pos (F : Type*) [Field F] [Finite F]
    (n d : ℕ) :
    0 < Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F d)) := by
  rw [Projectivization.card_of_finrank F _ (finrank_homogeneousSubmodule_fin_succ F n d)]
  exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
    ⟨0, Finset.mem_range.mpr (Nat.choose_pos (Nat.le_add_right n d)), by simp⟩

private theorem card_projectivization_mul_sub_one (F : Type*) [Field F] [Fintype F] (n d : ℕ) :
    (Fintype.card F - 1) * Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F d)) =
      Fintype.card F ^ ((n + d).choose n) - 1 := by
  rw [Projectivization.card_of_finrank F _ (finrank_homogeneousSubmodule_fin_succ F n d)]
  simp only [Nat.card_eq_fintype_card]
  exact mul_geom_sum_nat_eq Fintype.card_pos _

private theorem mul_sub_one_pow_le_sub_one_mul_pow {q a b k : ℕ}
    (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (q ^ a - 1) * (q ^ b - 1) * q ^ k ≤ (q - 1) * (q ^ (a + b + k) - 1) := by
  have hqa : 2 ≤ q ^ a := hq.trans (by simpa using Nat.pow_le_pow_right (by omega) ha)
  have hqb : 2 ≤ q ^ b := hq.trans (by simpa using Nat.pow_le_pow_right (by omega) hb)
  have hqk : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
  have h1 : (q ^ a - 1) * (q ^ b - 1) ≤ q ^ (a + b) - 1 := by
    zify [show 1 ≤ q ^ a by omega, show 1 ≤ q ^ b by omega,
      Nat.one_le_pow (a + b) q (by omega)]
    rw [pow_add]; nlinarith
  have h2 : (q ^ a - 1) * (q ^ b - 1) * q ^ k ≤ q ^ (a + b + k) - 1 := by
    calc
      (q ^ a - 1) * (q ^ b - 1) * q ^ k ≤ (q ^ (a + b) - 1) * q ^ k := Nat.mul_le_mul_right _ h1
      _ = q ^ (a + b) * q ^ k - q ^ k := by rw [Nat.sub_mul, one_mul]
      _ = q ^ (a + b + k) - q ^ k := by rw [← pow_add]
      _ ≤ q ^ (a + b + k) - 1 := Nat.sub_le_sub_left hqk _
  exact h2.trans (by simpa using Nat.mul_le_mul_right (q ^ (a + b + k) - 1) (by omega : 1 ≤ q - 1))

private theorem natCard_prod_projectivization_div_le (F : Type*) [Field F] [Fintype F]
    {n d i : ℕ} (hn : 2 ≤ n) (hi : 1 ≤ i) (hid : i + 1 ≤ d) :
    (Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F i)) : ℝ) *
        (Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F (d - i))) : ℝ) /
        (Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F d)) : ℝ) ≤
      (Fintype.card F : ℝ) ^ (-combN n d i) := by
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let k : ℕ := (combN n d i).toNat
  have hk : (k : ℤ) = combN n d i := Int.toNat_of_nonneg (combN_nonneg hn hi hid)
  have ha1 : 1 ≤ (n + i).choose n := Nat.choose_pos (Nat.le_add_right n i)
  have hb1 : 1 ≤ (n + (d - i)).choose n := Nat.choose_pos (Nat.le_add_right n (d - i))
  have habk : (n + i).choose n + (n + (d - i)).choose n + k = (n + d).choose n := by
    have hsub : n + (d - i) = n + d - i := by omega
    have hcomb := combN_def n d i
    have hch : (n + d).choose d = (n + d).choose n :=
      Nat.choose_symm_of_eq_add (Nat.add_comm n d)
    rw [hch] at hcomb
    rw [hsub]
    omega
  have hnat : ((q - 1) * Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F i))) *
        ((q - 1) * Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F (d - i)))) * q ^ k ≤
      (q - 1) * ((q - 1) * Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F d))) := by
    rw [card_projectivization_mul_sub_one F n i, card_projectivization_mul_sub_one F n (d - i),
      card_projectivization_mul_sub_one F n d, ← habk]
    exact mul_sub_one_pow_le_sub_one_mul_pow hq2 ha1 hb1
  have hreal : ((q : ℝ) - 1) * ((q : ℝ) - 1) *
        (Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F i)) : ℝ) *
        (Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F (d - i))) : ℝ) * (q : ℝ) ^ k ≤
      ((q : ℝ) - 1) * ((q : ℝ) - 1) *
        (Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F d)) : ℝ) := by
    have hcast : (((q - 1 : ℕ) * Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F i)) *
          ((q - 1 : ℕ) * Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F (d - i)))) *
          q ^ k : ℕ) : ℝ) ≤
        (((q - 1 : ℕ) * ((q - 1 : ℕ) *
          Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F d))) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at hcast; linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    linarith
  have hPV_pos : (0 : ℝ) < Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F d)) := by
    exact_mod_cast natCard_projectivization_homogeneous_pos F n d
  rw [← hk, zpow_neg, zpow_natCast, ← one_div, div_le_div_iff₀ hPV_pos (by positivity)]
  nlinarith [sq_pos_of_pos hq1_pos]

private theorem isHomogeneous_mul_eq {σ K : Type*} [CommSemiring K] {p q : MvPolynomial σ K}
    {a b c : ℕ} (hp : p.IsHomogeneous a) (hq : q.IsHomogeneous b) (h : c = a + b) :
    (p * q).IsHomogeneous c := h ▸ hp.mul hq

private theorem card_reducible_le_sum_prod (F : Type*) [Field F] [Finite F]
    {n d : ℕ} (hd : 2 ≤ d) :
    Nat.card {p : ℙ F (homogeneousSubmodule (Fin (n + 1)) F d) //
        ¬ Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F)} ≤
      ∑ i ∈ Finset.Icc 1 (d / 2),
        Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F i)) *
          Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F (d - i))) := by
  classical
  let V := fun k ↦ homogeneousSubmodule (Fin (n + 1)) F k
  have hFiniteV : ∀ k, Finite ↥(V k) := fun _ ↦ Module.finite_of_finite F
  let I := (Finset.Icc 1 (d / 2) : Finset ℕ)
  let Dom := Σ i : I, ℙ F (V i.1) × ℙ F (V (d - i.1))
  let Cod := {p : ℙ F (V d) // ¬ Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F)}
  let mapProd : Dom → ℙ F (V d) := fun ⟨⟨i, hi⟩, p, q⟩ ↦
    have hid : d = i + (d - i) := by
      have hi_le : i ≤ d := (Finset.mem_Icc.mp hi).2.trans (Nat.div_le_self d 2)
      omega
    let gh : V d := ⟨(p.rep : MvPolynomial (Fin (n + 1)) F) * q.rep,
      (mem_homogeneousSubmodule d _).mpr (isHomogeneous_mul_eq p.rep.2 q.rep.2 hid)⟩
    have hgh0 : gh ≠ 0 := fun h ↦ by
      rcases mul_eq_zero.mp (congrArg Subtype.val h) with hp0 | hq0
      · exact p.rep_ne_zero (Subtype.ext hp0)
      · exact q.rep_ne_zero (Subtype.ext hq0)
    Projectivization.mk F gh hgh0
  have hsurj : ∀ r : Cod, ∃ x : Dom, mapProd x = r.1 := by
    rintro ⟨r, hr⟩
    have hr0 : (r.rep : MvPolynomial (Fin (n + 1)) F) ≠ 0 := fun h ↦
      r.rep_ne_zero (Subtype.ext h)
    rw [r.rep.2.irreducible_iff_not_exists_mul hr0 (by omega), not_not] at hr
    obtain ⟨d₁, d₂, hd₁, hd₂, hsum, g, h, hg, hh, hmul⟩ := hr
    have hpair : ∃ (i : ℕ) (hi : i ∈ I) (g' h' : MvPolynomial (Fin (n + 1)) F),
        g'.IsHomogeneous i ∧ h'.IsHomogeneous (d - i) ∧
          (r.rep : MvPolynomial (Fin (n + 1)) F) = g' * h' := by
      by_cases hhalf : d₁ ≤ d / 2
      · exact ⟨d₁, Finset.mem_Icc.mpr ⟨hd₁, hhalf⟩, g, h, hg,
          by rwa [show d - d₁ = d₂ by omega], hmul⟩
      · exact ⟨d₂, Finset.mem_Icc.mpr ⟨hd₂, by omega⟩, h, g, hh,
          by rwa [show d - d₂ = d₁ by omega], by rw [hmul, mul_comm]⟩
    obtain ⟨i, hi, g', h', hg', hh', hgh'⟩ := hpair
    have hg'0 : g' ≠ 0 := fun h0 ↦ hr0 (by simp [hgh', h0])
    have hh'0 : h' ≠ 0 := fun h0 ↦ hr0 (by simp [hgh', h0])
    let gV : V i := ⟨g', (mem_homogeneousSubmodule i g').mpr hg'⟩
    let hV : V (d - i) := ⟨h', (mem_homogeneousSubmodule (d - i) h').mpr hh'⟩
    have hgV0 : gV ≠ 0 := fun h0 ↦ hg'0 (congrArg Subtype.val h0)
    have hhV0 : hV ≠ 0 := fun h0 ↦ hh'0 (congrArg Subtype.val h0)
    let p := Projectivization.mk F gV hgV0
    let q := Projectivization.mk F hV hhV0
    refine ⟨⟨⟨i, hi⟩, p, q⟩, ?_⟩
    obtain ⟨c₁, hc₁⟩ := Projectivization.exists_smul_eq_mk_rep F gV hgV0
    obtain ⟨c₂, hc₂⟩ := Projectivization.exists_smul_eq_mk_rep F hV hhV0
    have hp_val : (p.rep : MvPolynomial (Fin (n + 1)) F) = C (c₁ : F) * g' := by
      simpa [p, gV, Units.smul_def, smul_eq_C_mul] using congrArg Subtype.val hc₁.symm
    have hq_val : (q.rep : MvPolynomial (Fin (n + 1)) F) = C (c₂ : F) * h' := by
      simpa [q, hV, Units.smul_def, smul_eq_C_mul] using congrArg Subtype.val hc₂.symm
    have hprod_val :
        (p.rep : MvPolynomial (Fin (n + 1)) F) * (q.rep : MvPolynomial (Fin (n + 1)) F) =
          C ((c₁ * c₂ : Fˣ) : F) * (r.rep : MvPolynomial (Fin (n + 1)) F) := by
      rw [hp_val, hq_val, hgh', Units.val_mul, map_mul]; ring
    dsimp only [mapProd]; conv_rhs => rw [← r.mk_rep]
    refine (Projectivization.mk_eq_mk_iff F _ _ _ _).mpr ⟨c₁ * c₂, Subtype.ext ?_⟩
    simpa [Units.smul_def, smul_eq_C_mul] using hprod_val.symm
  have hle : Nat.card Cod ≤ Nat.card Dom :=
    Nat.card_le_card_of_injective (fun r ↦ Classical.choose (hsurj r)) fun r₁ r₂ hEq ↦
      Subtype.ext ((Classical.choose_spec (hsurj r₁)).symm.trans
        ((congrArg mapProd hEq).trans (Classical.choose_spec (hsurj r₂))))
  have hDom : Nat.card Dom = ∑ i ∈ I, Nat.card (ℙ F (V i)) * Nat.card (ℙ F (V (d - i))) := by
    rw [natCard_sigma_eq_sum (fun _ ↦ inferInstance)]
    simp_rw [Nat.card_prod]
    exact Finset.sum_coe_sort I (fun i ↦ Nat.card (ℙ F (V i)) * Nat.card (ℙ F (V (d - i))))
  exact hle.trans_eq hDom

/-- Upper bound $t_1 \le u_1$ for $n \ge 2$ and $d \ge 1$. -/
theorem baseReducibleFraction_le_combU1 {F : Type*} [Field F] [Fintype F]
    {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    baseReducibleFraction F n d ≤ combU1 (Fintype.card F) n d := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have hempty : IsEmpty {p : ℙ F (homogeneousSubmodule (Fin (n + 1)) F 1) //
        ¬ Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F)} :=
      ⟨fun ⟨p, hp⟩ ↦ hp (irreducible_of_isHomogeneous_one p.rep.2
        fun h0 ↦ p.rep_ne_zero (Subtype.ext h0))⟩
    rw [baseReducibleFraction_def, Nat.card_eq_zero.mpr (Or.inl hempty), Nat.cast_zero, zero_div]
    exact combU1_nonneg (Fintype.card F) n 1
  · have hPV_pos : (0 : ℝ) < Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F d)) := by
      exact_mod_cast natCard_projectivization_homogeneous_pos F n d
    have hreal :
        (Nat.card {p : ℙ F (homogeneousSubmodule (Fin (n + 1)) F d) //
            ¬ Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F)} : ℝ) ≤
          ∑ i ∈ Finset.Icc 1 (d / 2),
            (Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F i)) : ℝ) *
              (Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F (d - i))) : ℝ) := by
      exact_mod_cast card_reducible_le_sum_prod F (n := n) hd2
    rw [baseReducibleFraction_def, combU1_def]
    calc _ ≤ (∑ i ∈ Finset.Icc 1 (d / 2),
              (Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F i)) : ℝ) *
                (Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F (d - i))) : ℝ)) /
              (Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F d)) : ℝ) :=
            div_le_div_of_nonneg_right hreal hPV_pos.le
      _ = ∑ i ∈ Finset.Icc 1 (d / 2),
            (Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F i)) : ℝ) *
              (Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F (d - i))) : ℝ) /
              (Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F d)) : ℝ) := by
            rw [div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv]
      _ ≤ ∑ i ∈ Finset.Icc 1 (d / 2), (Fintype.card F : ℝ) ^ (-combN n d i) :=
            Finset.sum_le_sum fun i hi ↦ natCard_prod_projectivization_div_le F hn
              (Finset.mem_Icc.mp hi).1 (by have := (Finset.mem_Icc.mp hi).2; omega)

/-- For $n = 2$, $|F| \ge 3$, and $d \ge 6$, $t_1 \le \frac{29}{27} |F|^{2 - d}$. -/
theorem lem_t1_a {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (hq : 3 ≤ Fintype.card F) (hd : 6 ≤ d) :
    baseReducibleFraction F 2 d ≤ (29 / 27 : ℝ) * (Fintype.card F : ℝ) ^ ((2 : ℤ) - d) :=
  (baseReducibleFraction_le_combU1 le_rfl (by omega)).trans (lem_u1_a hq hd)

/-- For $n \ge 3$, $|F| \ge 3$, and $d \ge 3$,
$t_1 \le \frac{3}{2} |F|^{-n(n + d - 1)/2 + n + 1}$. -/
theorem lem_t1_b {F : Type*} [Field F] [Fintype F] {n d : ℕ}
    (hn : 3 ≤ n) (hq : 3 ≤ Fintype.card F) (hd : 3 ≤ d) :
    baseReducibleFraction F n d ≤
      (3 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (-(((n : ℝ) * (n + d - 1 : ℝ)) / 2) + n + 1) :=
  (baseReducibleFraction_le_combU1 (by omega) (by omega)).trans (lem_u1_b hn hq hd)

end BoundsT1

section BoundsT2

private theorem frobeniusPow_eq_fixedField_inst (F : Type*) [Field F] [Fintype F] (s : ℕ) :
    IntermediateField.frobeniusPow F (AlgebraicClosure F) s =
      IntermediateField.fixedField
        (Subgroup.zpowers
          (FiniteField.frobeniusAlgEquivOfAlgebraic F (AlgebraicClosure F) ^ s)) :=
  IntermediateField.ext fun _ ↦ by
    rw [IntermediateField.mem_frobeniusPow, IntermediateField.mem_fixedField_zpowers_iff,
      AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
      Nat.card_eq_fintype_card]

private theorem finrank_frobeniusPow (F : Type*) [Field F] [Finite F] {s : ℕ} (hs : s ≠ 0) :
    Module.finrank F (IntermediateField.frobeniusPow F (AlgebraicClosure F) s) = s := by
  let _ := Fintype.ofFinite F
  rw [frobeniusPow_eq_fixedField_inst]
  exact TauCeti.finrank_fixedField_zpowers_frobeniusAlgEquivOfAlgebraic_pow F
    (AlgebraicClosure F) hs

private theorem natCard_frobeniusPow (F : Type*) [Field F] [Fintype F] {s : ℕ} (hs : s ≠ 0) :
    Nat.card (IntermediateField.frobeniusPow F (AlgebraicClosure F) s) = Fintype.card F ^ s := by
  rw [frobeniusPow_eq_fixedField_inst]
  exact TauCeti.natCard_fixedField_zpowers_frobeniusAlgEquivOfAlgebraic_pow F
    (AlgebraicClosure F) hs

private theorem intermediateField_eq_frobeniusPow_of_finrank {F : Type*} [Field F] [Finite F]
    {E : IntermediateField F (AlgebraicClosure F)} {s : ℕ} (hs : 0 < s)
    (hE : Module.finrank F E = s) :
    E = IntermediateField.frobeniusPow F (AlgebraicClosure F) s := by
  have := Fintype.ofFinite F
  have hEs_fin := finrank_frobeniusPow F hs.ne'
  have hfinEs : FiniteDimensional F (IntermediateField.frobeniusPow F (AlgebraicClosure F) s) :=
    Module.finite_of_finrank_pos (by rw [hEs_fin]; exact hs)
  have hfinE : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hE]; exact hs)
  have hFiniteE : Finite E := Module.finite_of_finite F
  have hFintypeE : Fintype E := Fintype.ofFinite E
  have hcardE : Fintype.card E = Fintype.card F ^ s := by
    rw [Module.card_eq_pow_finrank (K := F), hE]
  refine IntermediateField.eq_of_le_of_finrank_eq (fun x hx ↦ ?_) (by rw [hE, hEs_fin])
  rw [IntermediateField.mem_frobeniusPow, Nat.card_eq_fintype_card, ← hcardE]
  exact congrArg Subtype.val (FiniteField.pow_card (⟨x, hx⟩ : E))

private theorem mul_sub_one_pow_le_sub_one_mul_pow_t2 {q e a k : ℕ} (hq : 2 ≤ q) (he : 1 ≤ e) :
    (q - 1) * (q ^ a - 1) * q ^ k ≤ (q ^ e - 1) * (q ^ (a + k) - 1) := by
  have h1 : (q ^ a - 1) * q ^ k ≤ q ^ (a + k) - 1 := by
    rw [Nat.sub_mul, one_mul, ← pow_add]
    exact Nat.sub_le_sub_left (Nat.one_le_pow k q (by omega)) _
  calc (q - 1) * (q ^ a - 1) * q ^ k = (q - 1) * ((q ^ a - 1) * q ^ k) := by ring
    _ ≤ (q ^ e - 1) * (q ^ (a + k) - 1) :=
      Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.le_self_pow (by omega) q) 1) h1

private theorem natCard_frobeniusPow_projectivization_div_le (F : Type*) [Field F] [Fintype F]
    {n d e : ℕ} (hn : 2 ≤ n) (hd : 0 < d) (he : 1 < e) (hed : e ∣ d) :
    let Ee := IntermediateField.frobeniusPow F (AlgebraicClosure F) e
    (Nat.card (ℙ Ee (homogeneousSubmodule (Fin (n + 1)) Ee (d / e))) : ℝ) /
        (Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F d)) : ℝ) ≤
      (Fintype.card F : ℝ) ^ (-(combM n d e : ℤ)) := by
  intro Ee
  have hEe_card : Nat.card Ee = Fintype.card F ^ e := natCard_frobeniusPow F (by omega)
  have hFiniteEe : Finite Ee :=
    Nat.finite_of_card_ne_zero (by rw [hEe_card]; exact pow_ne_zero e Fintype.card_ne_zero)
  let q := Fintype.card F
  let k := combM n d e
  have hak : e * (d / e + n).choose n + k = (d + n).choose n := by
    have := mul_choose_div_add_le_choose_add hn hd he hed; dsimp only [k]; rw [combM_def]; omega
  have hcardEe_proj :
      (q ^ e - 1) * Nat.card (ℙ Ee (homogeneousSubmodule (Fin (n + 1)) Ee (d / e))) =
        q ^ (e * (d / e + n).choose n) - 1 := by
    rw [Projectivization.card_of_finrank Ee _ (finrank_homogeneousSubmodule_fin_succ Ee n (d / e)),
      hEe_card, Nat.add_comm n (d / e), mul_geom_sum_nat_eq (pow_pos Fintype.card_pos e),
      ← pow_mul]
  have hcardF_proj : (q - 1) * Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F d)) =
      q ^ ((d + n).choose n) - 1 := by
    rw [card_projectivization_mul_sub_one F n d, Nat.add_comm n d]
  have hnat : (q - 1) * ((q ^ e - 1) *
        Nat.card (ℙ Ee (homogeneousSubmodule (Fin (n + 1)) Ee (d / e)))) * q ^ k ≤
      (q ^ e - 1) * ((q - 1) * Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F d))) := by
    rw [hcardEe_proj, hcardF_proj, ← hak]
    exact mul_sub_one_pow_le_sub_one_mul_pow_t2 Fintype.one_lt_card (by omega)
  have hreal : ((q : ℝ) - 1) * ((q : ℝ) ^ e - 1) *
        (Nat.card (ℙ Ee (homogeneousSubmodule (Fin (n + 1)) Ee (d / e))) : ℝ) * (q : ℝ) ^ k ≤
      ((q : ℝ) - 1) * ((q : ℝ) ^ e - 1) *
        (Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F d)) : ℝ) := by
    have hcast : (((q - 1 : ℕ) * ((q ^ e - 1 : ℕ) *
          Nat.card (ℙ Ee (homogeneousSubmodule (Fin (n + 1)) Ee (d / e)))) * q ^ k : ℕ) : ℝ) ≤
        (((q ^ e - 1 : ℕ) * ((q - 1 : ℕ) *
          Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F d))) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hq1 : 1 ≤ q := Fintype.card_pos
    have hqe1 : 1 ≤ q ^ e := Nat.one_le_pow e q hq1
    push_cast [Nat.cast_sub hq1, Nat.cast_sub hqe1] at hcast
    linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast Fintype.one_lt_card
    linarith
  have hqe1_pos : (0 : ℝ) < (q : ℝ) ^ e - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) ^ e := by
      have h2q : 2 ≤ q := Fintype.one_lt_card
      exact_mod_cast (by have := Nat.le_self_pow (by omega : e ≠ 0) q; omega : 2 ≤ q ^ e)
    linarith
  have hPV_pos : (0 : ℝ) < Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F d)) := by
    exact_mod_cast natCard_projectivization_homogeneous_pos F n d
  rw [zpow_neg, zpow_natCast, ← one_div, div_le_div_iff₀ hPV_pos (by positivity)]
  nlinarith [mul_pos hq1_pos hqe1_pos]

private theorem isHomogeneous_prod_range_frobenius {F E σ : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] {g : MvPolynomial σ E} {k m : ℕ} (hg : g.IsHomogeneous m) :
    (∏ i ∈ Finset.range k, (frobeniusCoeffHom F E σ ^ i) g).IsHomogeneous (k * m) := by
  induction k with
  | zero => simpa using isHomogeneous_one σ E
  | succ k ih =>
    rw [Finset.prod_range_succ, Nat.succ_mul]
    exact ih.mul (hg.frobeniusCoeffHom_pow k)

private theorem frobeniusCoeffHom_prod_range_eq_self {F E σ : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] {e : ℕ} (he : 0 < e) {g : MvPolynomial σ E}
    (hfix : (frobeniusCoeffHom F E σ ^ e) g = g) :
    frobeniusCoeffHom F E σ (∏ i ∈ Finset.range e, (frobeniusCoeffHom F E σ ^ i) g) =
      ∏ i ∈ Finset.range e, (frobeniusCoeffHom F E σ ^ i) g := by
  let Φ := frobeniusCoeffHom F E σ
  have hshift : ∀ i ∈ Finset.range e, Φ ((Φ ^ i) g) = (Φ ^ (i + 1)) g := fun i _ ↦ by
    rw [pow_succ', AlgHom.mul_apply]
  rw [map_prod, Finset.prod_congr rfl hshift]
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_one_of_ne_zero he.ne'
  rw [ht, Finset.prod_range_succ, ← ht, hfix, ht, Finset.prod_range_succ', pow_zero,
    AlgHom.one_apply, mul_comm]

private theorem frobeniusPow_finite (F : Type*) [Field F] [Finite F] {e : ℕ} (he : e ≠ 0) :
    Finite (IntermediateField.frobeniusPow F (AlgebraicClosure F) e) := by
  have : Fintype F := Fintype.ofFinite F
  exact Nat.finite_of_card_ne_zero (by
    rw [natCard_frobeniusPow F he]; exact pow_ne_zero e Fintype.card_ne_zero)

private noncomputable def frobeniusNormPoly {F : Type*} [Field F] [Finite F] {n d e : ℕ}
    (q : ℙ (IntermediateField.frobeniusPow F (AlgebraicClosure F) e)
      (homogeneousSubmodule (Fin (n + 1))
        (IntermediateField.frobeniusPow F (AlgebraicClosure F) e) (d / e))) :
    MvPolynomial (Fin (n + 1)) (IntermediateField.frobeniusPow F (AlgebraicClosure F) e) :=
  ∏ i ∈ Finset.range e, (frobeniusCoeffHom F _ (Fin (n + 1)) ^ i) (q.rep : MvPolynomial _ _)

private theorem frobeniusNormPoly_fixed {F : Type*} [Field F] [Finite F] {n d e : ℕ}
    (he : 0 < e) (q : ℙ (IntermediateField.frobeniusPow F (AlgebraicClosure F) e)
      (homogeneousSubmodule (Fin (n + 1))
        (IntermediateField.frobeniusPow F (AlgebraicClosure F) e) (d / e))) :
    frobeniusCoeffHom F (IntermediateField.frobeniusPow F (AlgebraicClosure F) e) (Fin (n + 1))
        (frobeniusNormPoly q) = frobeniusNormPoly q := by
  have : Fintype F := Fintype.ofFinite F
  refine frobeniusCoeffHom_prod_range_eq_self he ?_
  ext mon; rw [coeff_frobeniusCoeffHom_pow, Nat.card_eq_fintype_card]
  have hmem := ((q.rep : MvPolynomial (Fin (n + 1))
    (IntermediateField.frobeniusPow F (AlgebraicClosure F) e)).coeff mon).2
  rw [IntermediateField.mem_frobeniusPow, Nat.card_eq_fintype_card] at hmem
  exact Eq.trans (SubmonoidClass.coe_pow ((q.rep : MvPolynomial (Fin (n + 1))
    (IntermediateField.frobeniusPow F (AlgebraicClosure F) e)).coeff mon)
      (Fintype.card F ^ e)) hmem

private noncomputable def frobeniusNormDescent {F : Type*} [Field F] [Finite F] {n d e : ℕ}
    (he : 0 < e) (q : ℙ (IntermediateField.frobeniusPow F (AlgebraicClosure F) e)
      (homogeneousSubmodule (Fin (n + 1))
        (IntermediateField.frobeniusPow F (AlgebraicClosure F) e) (d / e))) :
    MvPolynomial (Fin (n + 1)) F :=
  have := frobeniusPow_finite F he.ne'
  Classical.choose ((frobeniusCoeffHom_eq_self_iff (frobeniusNormPoly q)).mp
    (frobeniusNormPoly_fixed he q))

private theorem map_frobeniusNormDescent {F : Type*} [Field F] [Finite F] {n d e : ℕ}
    (he : 0 < e) (q : ℙ (IntermediateField.frobeniusPow F (AlgebraicClosure F) e)
      (homogeneousSubmodule (Fin (n + 1))
        (IntermediateField.frobeniusPow F (AlgebraicClosure F) e) (d / e))) :
    (frobeniusNormDescent he q).map
        (algebraMap F (IntermediateField.frobeniusPow F (AlgebraicClosure F) e)) =
      frobeniusNormPoly q := by
  have := frobeniusPow_finite F he.ne'
  exact Classical.choose_spec ((frobeniusCoeffHom_eq_self_iff (frobeniusNormPoly q)).mp
    (frobeniusNormPoly_fixed he q))

private theorem card_geomOnly_le_sum_frobenius (F : Type*) [Field F] [Finite F]
    {n d : ℕ} (hd : 0 < d) :
    Nat.card {p : ℙ F (homogeneousSubmodule (Fin (n + 1)) F d) //
        Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F) ∧
          ¬ (p.rep : MvPolynomial (Fin (n + 1)) F).IsAbsolutelyIrreducible} ≤
      ∑ e ∈ (Nat.divisors d).filter (1 < ·),
        let Ee := IntermediateField.frobeniusPow F (AlgebraicClosure F) e
        Nat.card (ℙ Ee (homogeneousSubmodule (Fin (n + 1)) Ee (d / e))) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  let Ee := fun e : ℕ ↦ IntermediateField.frobeniusPow F (AlgebraicClosure F) e
  let V := fun (K : Type _) [Field K] (k : ℕ) ↦ homogeneousSubmodule (Fin (n + 1)) K k
  have hFiniteVF : Finite ↥(V F d) := Module.finite_of_finite F
  let D := (Nat.divisors d).filter (1 < ·)
  let Dom := Σ e : D, ℙ (Ee e.1) (V (Ee e.1) (d / e.1))
  let Cod := {p : ℙ F (V F d) //
    Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F) ∧
      ¬ (p.rep : MvPolynomial (Fin (n + 1)) F).IsAbsolutelyIrreducible}
  let mapNorm : Dom → ℙ F (V F d) := fun ⟨⟨e, he⟩, q⟩ ↦
    have he_mem := Finset.mem_filter.mp he
    have hed : e ∣ d := (Nat.mem_divisors.mp he_mem.1).1
    have he0 : 0 < e := by have := he_mem.2; omega
    have hFiniteEe : Finite (Ee e) := frobeniusPow_finite F he0.ne'
    have hN_hom : (frobeniusNormPoly q).IsHomogeneous d := by
      have hprod := isHomogeneous_prod_range_frobenius (F := F) (k := e) q.rep.2
      rwa [Nat.mul_div_cancel' hed] at hprod
    have hN_ne : frobeniusNormPoly q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ by
      have : Algebra.IsAlgebraic F (Ee e) := Algebra.IsAlgebraic.of_finite F (Ee e)
      have h0' : (frobeniusCoeffEquiv (F := F) (E := Ee e) (σ := Fin (n + 1)) ^ i)
          (q.rep : MvPolynomial (Fin (n + 1)) (Ee e)) = 0 := by rwa [frobeniusCoeffEquiv_pow_apply]
      exact q.rep_ne_zero (Subtype.ext ((frobeniusCoeffEquiv (F := F) (E := Ee e)
        (σ := Fin (n + 1)) ^ i).injective (h0'.trans (map_zero _).symm)))
    have hf₀_map := map_frobeniusNormDescent he0 q
    have hf₀_hom : (frobeniusNormDescent he0 q).IsHomogeneous d := fun mon hmon ↦ hN_hom <| by
      rw [← hf₀_map, coeff_map]; exact (map_ne_zero (algebraMap F (Ee e))).mpr hmon
    have hf₀_ne : frobeniusNormDescent he0 q ≠ 0 := fun h0 ↦
      hN_ne (by rw [← hf₀_map, h0, map_zero])
    Projectivization.mk F ⟨frobeniusNormDescent he0 q, (mem_homogeneousSubmodule d _).mpr hf₀_hom⟩
      (fun h0 ↦ hf₀_ne (congrArg Subtype.val h0))
  have hsurj : ∀ p : Cod, ∃ x : Dom, mapNorm x = p.1 := by
    rintro ⟨p, hp_irr, hp_notabs⟩
    let f : MvPolynomial (Fin (n + 1)) F := p.rep
    obtain ⟨s, m, E, g, hs_pos, hm_pos, hsm, hE_fin, hg_hom, hg_abs, hfact, _, hs_iff⟩ :=
      exists_frobenius_factorization_of_irreducible_isHomogeneous p.rep.2 hp_irr
    have hs1 : 1 < s := by by_contra! hs_le; exact hp_notabs (hs_iff.mp (by omega : s = 1))
    have hs_mem : s ∈ D := Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨⟨m, hsm.symm⟩, hd.ne'⟩, hs1⟩
    have hEE : E = Ee s := intermediateField_eq_frobeniusPow_of_finrank hs_pos hE_fin
    have hm_eq : m = d / s := by rw [← hsm, Nat.mul_div_cancel_left m hs_pos]
    cases hEE
    have hFiniteEs := frobeniusPow_finite F hs_pos.ne'
    have hModFinEs : Module.Finite F (Ee s) :=
      Module.finite_of_finrank_pos (by rw [hE_fin]; exact hs_pos)
    let gV : V (Ee s) (d / s) := ⟨g, (mem_homogeneousSubmodule (d / s) g).mpr (hm_eq ▸ hg_hom)⟩
    have hgV0 : gV ≠ 0 := fun h0 ↦ hg_abs.ne_zero (congrArg Subtype.val h0)
    let q := Projectivization.mk (Ee s) gV hgV0
    refine ⟨⟨⟨s, hs_mem⟩, q⟩, ?_⟩
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep (Ee s) gV hgV0
    have hq_val : (q.rep : MvPolynomial (Fin (n + 1)) (Ee s)) = C (c : Ee s) * g := by
      simpa [q, gV, Units.smul_def, smul_eq_C_mul] using congrArg Subtype.val hc.symm
    have hN_eq : frobeniusNormPoly q =
        C (algebraMap F (Ee s) (Algebra.norm F (c : Ee s))) * f.map (algebraMap F (Ee s)) := by
      have hnorm : ∏ i ∈ Finset.range s, (c : Ee s) ^ (Nat.card F ^ i) =
          algebraMap F (Ee s) (Algebra.norm F (c : Ee s)) := by
        rw [FiniteField.algebraMap_norm_eq_prod_pow F (Ee s) (c : Ee s), hE_fin]
      dsimp only [frobeniusNormPoly]
      simp_rw [hq_val, map_mul, frobeniusCoeffHom_pow_C, Finset.prod_mul_distrib]
      rw [← map_prod (C : Ee s →+* MvPolynomial (Fin (n + 1)) (Ee s)), hnorm, ← hfact]
    have hf₀_eq : frobeniusNormDescent hs_pos q = C (Algebra.norm F (c : Ee s)) * f := by
      apply map_injective (algebraMap F (Ee s)) (algebraMap F (Ee s)).injective
      rw [map_frobeniusNormDescent hs_pos q, hN_eq, map_mul, map_C]
    have hnorm_ne : Algebra.norm F (c : Ee s) ≠ 0 := by
      rw [ne_eq, Algebra.norm_eq_zero_iff]; exact c.ne_zero
    dsimp only [mapNorm]; conv_rhs => rw [← p.mk_rep]
    refine (Projectivization.mk_eq_mk_iff F _ _ _ _).mpr ⟨Units.mk0 _ hnorm_ne, Subtype.ext ?_⟩
    simpa [f, Units.smul_def, smul_eq_C_mul] using hf₀_eq.symm
  have hFinP : ∀ e : D, Finite (ℙ (Ee e.1) (V (Ee e.1) (d / e.1))) := fun e ↦ by
    have he := (Finset.mem_filter.mp e.2).2
    have := frobeniusPow_finite F (by omega : e.1 ≠ 0)
    have : Finite ↥(V (Ee e.1) (d / e.1)) := Module.finite_of_finite (Ee e.1)
    exact inferInstance
  have hle : Nat.card Cod ≤ Nat.card Dom :=
    Nat.card_le_card_of_injective (fun p ↦ Classical.choose (hsurj p)) fun p₁ p₂ hEq ↦
      Subtype.ext ((Classical.choose_spec (hsurj p₁)).symm.trans
        ((congrArg mapNorm hEq).trans (Classical.choose_spec (hsurj p₂))))
  have hDom : Nat.card Dom = ∑ e ∈ D, Nat.card (ℙ (Ee e) (V (Ee e) (d / e))) := by
    rw [natCard_sigma_eq_sum hFinP,
      Finset.sum_coe_sort D (fun e ↦ Nat.card (ℙ (Ee e) (V (Ee e) (d / e))))]
  exact hle.trans_eq hDom

/-- Upper bound $t_2 \le u_2$ for $n \ge 2$. -/
theorem geomOnlyReducibleFraction_le_combU2 {F : Type*} [Field F] [Fintype F]
    {n d : ℕ} (hn : 2 ≤ n) :
    geomOnlyReducibleFraction F n d ≤ combU2 (Fintype.card F) n d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hempty : IsEmpty {p : ℙ F (homogeneousSubmodule (Fin (n + 1)) F 0) //
        Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F) ∧
          ¬ (p.rep : MvPolynomial (Fin (n + 1)) F).IsAbsolutelyIrreducible} := by
      refine ⟨fun ⟨p, hp_irr, _⟩ ↦ ?_⟩
      have hp0 : (p.rep : MvPolynomial (Fin (n + 1)) F) ≠ 0 := fun h ↦ p.rep_ne_zero (Subtype.ext h)
      exact hp_irr.not_isUnit ((isUnit_iff_totalDegree_eq_zero hp0).mpr (p.rep.2.totalDegree hp0))
    rw [geomOnlyReducibleFraction_def, Nat.card_eq_zero.mpr (Or.inl hempty), Nat.cast_zero,
      zero_div]
    exact combU2_nonneg (Fintype.card F) n 0
  · have hPV_pos : (0 : ℝ) < Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F d)) := by
      exact_mod_cast natCard_projectivization_homogeneous_pos F n d
    have hreal :
        (Nat.card {p : ℙ F (homogeneousSubmodule (Fin (n + 1)) F d) //
            Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F) ∧
              ¬ (p.rep : MvPolynomial (Fin (n + 1)) F).IsAbsolutelyIrreducible} : ℝ) ≤
          ∑ e ∈ (Nat.divisors d).filter (1 < ·),
            let Ee := IntermediateField.frobeniusPow F (AlgebraicClosure F) e
            (Nat.card (ℙ Ee (homogeneousSubmodule (Fin (n + 1)) Ee (d / e))) : ℝ) := by
      have hsum_nat := card_geomOnly_le_sum_frobenius F (n := n) hd_pos
      have hcast := (Nat.cast_le (α := ℝ)).mpr hsum_nat
      push_cast at hcast; exact hcast
    rw [geomOnlyReducibleFraction_def, combU2_def]
    calc _ ≤ (∑ e ∈ (Nat.divisors d).filter (1 < ·),
              let Ee := IntermediateField.frobeniusPow F (AlgebraicClosure F) e
              (Nat.card (ℙ Ee (homogeneousSubmodule (Fin (n + 1)) Ee (d / e))) : ℝ)) /
              (Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F d)) : ℝ) :=
            div_le_div_of_nonneg_right hreal hPV_pos.le
      _ = ∑ e ∈ (Nat.divisors d).filter (1 < ·),
            let Ee := IntermediateField.frobeniusPow F (AlgebraicClosure F) e
            (Nat.card (ℙ Ee (homogeneousSubmodule (Fin (n + 1)) Ee (d / e))) : ℝ) /
              (Nat.card (ℙ F (homogeneousSubmodule (Fin (n + 1)) F d)) : ℝ) := by
            rw [div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv]
      _ ≤ ∑ e ∈ (Nat.divisors d).filter (1 < ·), (Fintype.card F : ℝ) ^ (-(combM n d e : ℤ)) :=
            Finset.sum_le_sum fun e he ↦ by
              rw [Finset.mem_filter, Nat.mem_divisors] at he
              exact natCard_frobeniusPow_projectivization_div_le F hn hd_pos he.2 he.1.1

/-- For $n \ge 2$, $|F| \ge 3$, and $d \ge 3$,
$t_2 \le (d - 1) |F|^{-\frac{1}{4}\binom{n}{2} d^2 + d - 1}$. -/
theorem lem_t2 {F : Type*} [Field F] [Fintype F] {n d : ℕ}
    (hn : 2 ≤ n) (hq : 3 ≤ Fintype.card F) (hd : 3 ≤ d) :
    geomOnlyReducibleFraction F n d ≤
      (d - 1 : ℝ) * (Fintype.card F : ℝ) ^
        (-((1 / 4 : ℝ) * (n.choose 2 : ℝ) * (d : ℝ) ^ 2) + d - 1) :=
  (geomOnlyReducibleFraction_le_combU2 hn).trans (lem_u2 hn hq hd)

end BoundsT2

section SharperBounds

/-- **Sharper bound (`\label{prop:sharper-bounds}`):** if either $n = 2$, $d \ge 6$, $|F| \ge 3$ or
$n \ge 3$, $d \ge 3$, $|F| \ge 3$, then $(d - 1) t |F| \le 2$. -/
theorem prop_sharper_bounds {F : Type*} [Field F] [Fintype F] {n d : ℕ}
    (h : (n = 2 ∧ 6 ≤ d ∧ 3 ≤ Fintype.card F) ∨ (3 ≤ n ∧ 3 ≤ d ∧ 3 ≤ Fintype.card F)) :
    (d - 1 : ℝ) * geomReducibleFraction F n d * (Fintype.card F : ℝ) ≤ 2 := by
  rw [geomReducibleFraction_eq_add]
  rcases h with ⟨rfl, hd, hq⟩ | ⟨hn, hd, hq⟩
  · have ht : baseReducibleFraction F 2 d + geomOnlyReducibleFraction F 2 d ≤
        combV2 (Fintype.card F) d :=
      (add_le_add (baseReducibleFraction_le_combU1 le_rfl (by omega))
        (geomOnlyReducibleFraction_le_combU2 le_rfl)).trans (combU1_add_combU2_le_combV2 hq hd)
    have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (6 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hq0 : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
    exact (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left ht (mul_nonneg hd1 hq0) :
      ((d : ℝ) - 1) * (baseReducibleFraction F 2 d + geomOnlyReducibleFraction F 2 d) *
        (Fintype.card F : ℝ) ≤ (d - 1 : ℝ) * (Fintype.card F : ℝ) * combV2 (Fintype.card F) d).trans
      (lem_1004 hq hd)
  · have ht : baseReducibleFraction F n d + geomOnlyReducibleFraction F n d ≤
        combV1 (Fintype.card F) n d :=
      (add_le_add (baseReducibleFraction_le_combU1 (by omega) (by omega))
        (geomOnlyReducibleFraction_le_combU2 (by omega))).trans
        (combU1_add_combU2_le_combV1 hn hq hd)
    have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hq0 : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
    exact (by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left ht (mul_nonneg hd1 hq0) :
      ((d : ℝ) - 1) * (baseReducibleFraction F n d + geomOnlyReducibleFraction F n d) *
        (Fintype.card F : ℝ) ≤
        (d - 1 : ℝ) * (Fintype.card F : ℝ) * combV1 (Fintype.card F) n d).trans (lem_1005 hn hq hd)

end SharperBounds

end Papers.arxiv_2310_10361
