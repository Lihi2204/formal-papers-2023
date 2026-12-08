module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Mayeux, "Dilatations of categories",
   arXiv:2305.11303 (v2), https://arxiv.org/abs/2305.11303. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11303.Prerequisites.RingTheory.ReesAlgebra.Dilatation.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.SingleObj
public import Mathlib.CategoryTheory.SingleObj
public import Papers.arxiv_2305_11303.ExamplesAndErrata
public import Papers.arxiv_2305_11303.UniversalProperty

import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Positivity

/-!
# Ring/Semiring Dilatation Counterexample and Preadditive Remark

Formalizes the Case-2 refutation of Proposition `\ref{Ma}` in Section 5.0.2 and the preadditive
remark of Section 5.0.4 (`Dil_Cat_12112024arxiv.tex:919-930, 939-941`) of Arnaud Mayeux's
"Dilatations of categories" (`arXiv:2305.11303v2`), building on the faithful functor construction
`ringToDilatationFunctor` in `Papers.arxiv_2305_11303.ExamplesAndErrata`. Proposition `\ref{Ma}`
is stated in v2 for a commutative unital ring `A` (with semirings noted at `L929`), and our
counterexample `A = Polynomial ℤ` is a commutative unital ring (`CommRing (Polynomial ℤ)`).

## Main declarations

* `intPolyMaMulticenter`, `intPolyMaMulticenter_elem_mem`,
  `nonvacuity_semiringDilatation_counterexample`: counterexample multicenter on `ℤ[X]` with
  `ideal () = Ideal.span {2, Polynomial.X}` and `elem () = 2`, satisfying all standing hypotheses.
* `intPolyTargetElem`, `intPolyTargetElem_notMem_range_ringToDilatationFunctor`,
  `not_full_ringToDilatationFunctor_intPoly`, `not_exists_full_functor_over_intPoly`,
  `not_exists_equiv_over_intPoly`: Case-2 refutation of Proposition `\ref{Ma}`
  (`L919-930`), showing `(X / 2)^2 + 1` is missed and no `SingleObj ℤ[X]`-commuting
  functor is full or an equivalence.
* `not_exists_preadditive_additive_theta_intPoly`: Section 5.0.4 remark (`L939-941`),
  showing `Dilatation (ringCenter intPolyMaMulticenter)` admits no preadditive structure making
  `Dilatation.theta` additive.

## Formalization notes

* Proposition `\ref{Ma}` (`Dil_Cat_12112024arxiv.tex:919-930`) claims an identification of
  `C`-functors `C[{(a_i)⁻¹ ∘ M_i}] = C[{M_i / a_i}]`. For the commutative unital ring `A = ℤ[X]`,
  `a = 2`, and `M = (2, X)`, the canonical functor `ringToDilatationFunctor` is faithful but
  misses `(X / 2)^2 + 1`, and no `SingleObj ℤ[X]`-commuting functor can be full or an equivalence.
-/

public section

namespace Papers.arxiv_2305_11303

open CategoryTheory CategoryTheory.Category
open PaperLib

section SemiringRefutation

/-- Counterexample multicenter on `ℤ[X]` satisfying the standing hypothesis `elem ∈ ideal`:
`ideal () = Ideal.span {2, X}` and `elem () = 2`. -/
@[expose, reducible]
noncomputable def intPolyMaMulticenter : RingTheory.Multicenter (Polynomial ℤ) where
  index := Unit
  ideal _ := Ideal.span {2, Polynomial.X}
  elem _ := 2

theorem intPolyMaMulticenter_elem_mem :
    ∀ i, intPolyMaMulticenter.elem i ∈ intPolyMaMulticenter.ideal i :=
  fun _ ↦ Ideal.subset_span (Set.mem_insert _ _)

/-- Non-vacuity witness confirming all standing hypotheses of Proposition `\ref{Ma}` hold on
`intPolyMaMulticenter` (over the commutative unital ring `Polynomial ℤ`). -/
theorem nonvacuity_semiringDilatation_counterexample :
    Nontrivial (Polynomial ℤ) ∧
      (∀ i, intPolyMaMulticenter.elem i ∈ intPolyMaMulticenter.ideal i) ∧
      (intPolyMaMulticenter.elem () ∈ nonZeroDivisors (Polynomial ℤ)) ∧
      Nontrivial intPolyMaMulticenter.Dilatation ∧
      Function.Injective (algebraMap (Polynomial ℤ) intPolyMaMulticenter.Dilatation) := by
  have hnz : intPolyMaMulticenter.elem () ∈ nonZeroDivisors (Polynomial ℤ) := by
    rw [mem_nonZeroDivisors_iff_ne_zero]
    norm_num
  have hinj : Function.Injective (algebraMap (Polynomial ℤ) intPolyMaMulticenter.Dilatation) :=
    RingTheory.Multicenter.Dilatation.algebraMap_injective_of_mem_nonZeroDivisors _ fun _ ↦ hnz
  exact ⟨inferInstance, intPolyMaMulticenter_elem_mem, hnz, hinj.nontrivial, hinj⟩

private theorem x_mem_intPolyMa_ideal : Polynomial.X ∈ intPolyMaMulticenter.ideal () :=
  Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- Target element `(X / 2)^2 + 1 = (X^2 + 4) / 4` in `intPolyMaMulticenter.Dilatation`, which
lies outside the image of `ringToDilatationFunctor`. -/
noncomputable def intPolyTargetElem : intPolyMaMulticenter.Dilatation :=
  (RingTheory.Multicenter.Dilatation.fracSingle intPolyMaMulticenter () Polynomial.X
    (intPolyMaMulticenter.mem_largeIdeal_of_mem_ideal x_mem_intPolyMa_ideal)) ^ 2 + 1

private theorem isRegular_four_intPoly :
    IsRegular (algebraMap (Polynomial ℤ) intPolyMaMulticenter.Dilatation 4) := by
  rw [show (4 : Polynomial ℤ) = 2 * 2 from by norm_num, map_mul]
  exact (isRegular_algebraMap_elem intPolyMaMulticenter ()).mul
    (isRegular_algebraMap_elem intPolyMaMulticenter ())

private theorem four_mul_intPolyTargetElem :
    algebraMap (Polynomial ℤ) intPolyMaMulticenter.Dilatation 4 * intPolyTargetElem =
      algebraMap (Polynomial ℤ) intPolyMaMulticenter.Dilatation (Polynomial.X ^ 2 + 4) := by
  have hX : Polynomial.X ∈ intPolyMaMulticenter.largeIdeal () :=
    intPolyMaMulticenter.mem_largeIdeal_of_mem_ideal x_mem_intPolyMa_ideal
  have hfrac2 := RingTheory.Multicenter.Dilatation.algebraMap_elem_mul_fracSingle
    intPolyMaMulticenter () Polynomial.X hX
  calc
    algebraMap (Polynomial ℤ) intPolyMaMulticenter.Dilatation 4 * intPolyTargetElem
        = (algebraMap (Polynomial ℤ) intPolyMaMulticenter.Dilatation 2 *
            RingTheory.Multicenter.Dilatation.fracSingle intPolyMaMulticenter ()
              Polynomial.X hX) ^ 2 +
          algebraMap (Polynomial ℤ) intPolyMaMulticenter.Dilatation 4 := by
          simp only [intPolyTargetElem, mul_add, mul_one,
            show (4 : Polynomial ℤ) = 2 ^ 2 from by norm_num, map_pow, mul_pow]
    _ = algebraMap (Polynomial ℤ) intPolyMaMulticenter.Dilatation (Polynomial.X ^ 2 + 4) := by
        rw [hfrac2, ← map_pow, ← map_add]

private theorem intPolyTargetElem_eq_frac :
    ∃ hmem : Polynomial.X ^ 2 + 4 ∈
        intPolyMaMulticenter.prodLargeIdealPower (Finsupp.single () 2),
      intPolyTargetElem =
        RingTheory.Multicenter.Dilatation.frac intPolyMaMulticenter (Finsupp.single () 2)
          (Polynomial.X ^ 2 + 4) hmem := by
  have hX : Polynomial.X ∈ intPolyMaMulticenter.largeIdeal () :=
    intPolyMaMulticenter.mem_largeIdeal_of_mem_ideal x_mem_intPolyMa_ideal
  have h2 : (2 : Polynomial ℤ) ∈ intPolyMaMulticenter.largeIdeal () :=
    intPolyMaMulticenter.elem_mem_largeIdeal ()
  have hsq : Polynomial.X ^ 2 + 4 ∈ intPolyMaMulticenter.largeIdeal () ^ 2 := by
    refine Ideal.add_mem _ (Ideal.pow_mem_pow hX 2) ?_
    simpa [show (4 : Polynomial ℤ) = 2 ^ 2 from by norm_num] using Ideal.pow_mem_pow h2 2
  have hmem : Polynomial.X ^ 2 + 4 ∈
      intPolyMaMulticenter.prodLargeIdealPower (Finsupp.single () 2) := by
    rw [RingTheory.Multicenter.prodLargeIdealPower_single]
    exact hsq
  refine ⟨hmem, isRegular_four_intPoly.left ?_⟩
  dsimp only
  rw [four_mul_intPolyTargetElem]
  simpa [show (4 : Polynomial ℤ) = 2 ^ 2 from by norm_num] using
    (RingTheory.Multicenter.Dilatation.algebraMap_elem_pow_mul_frac intPolyMaMulticenter ()
      2 (Polynomial.X ^ 2 + 4) hmem).symm

private theorem intPoly_exists_list_rep
    {X Y : Dilatation (ringCenter intPolyMaMulticenter)} (f : X ⟶ Y) :
    ∃ l : List (intPolyMaMulticenter.ideal ()),
      (ringToDilatationFunctor intPolyMaMulticenter).map f =
        (l.map fun m ↦ RingTheory.Multicenter.Dilatation.fracSingle intPolyMaMulticenter () m.1
          (intPolyMaMulticenter.mem_largeIdeal_of_mem_ideal m.2)).prod := by
  let MC := ringCenter intPolyMaMulticenter
  let Φ := ringToDilatationFunctor intPolyMaMulticenter
  refine Dilatation.induction_hom MC (P := fun {X Y} f ↦
    ∃ l : List (intPolyMaMulticenter.ideal ()),
      Φ.map f = (l.map fun m ↦ RingTheory.Multicenter.Dilatation.fracSingle
        intPolyMaMulticenter () m.1 (intPolyMaMulticenter.mem_largeIdeal_of_mem_ideal m.2)).prod)
    ?_ ?_ ?_ f
  · intro X₀ Y₀ a
    cases X₀; cases Y₀
    let a' : Polynomial ℤ := a
    have h2a : (2 : Polynomial ℤ) * a' ∈ intPolyMaMulticenter.ideal () :=
      (intPolyMaMulticenter.ideal ()).mul_mem_right a' (intPolyMaMulticenter_elem_mem ())
    refine ⟨[⟨(2 : Polynomial ℤ) * a', h2a⟩], ?_⟩
    change Φ.map (Dilatation.ofHom MC (X := SingleObj.star (Polynomial ℤ))
        (Y := SingleObj.star (Polynomial ℤ)) a') = _
    rw [ringToDilatationFunctor_map_ofHom intPolyMaMulticenter a']
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    apply (isRegular_algebraMap_elem intPolyMaMulticenter ()).left
    dsimp only
    rw [RingTheory.Multicenter.Dilatation.algebraMap_elem_mul_fracSingle, map_mul]
  · intro X₀ i m hm
    cases X₀; cases i
    have hmi : (m : Polynomial ℤ) ∈ intPolyMaMulticenter.ideal () := by
      rw [ringCenter_sieve_eq_of_mem intPolyMaMulticenter intPolyMaMulticenter_elem_mem ()] at hm
      exact hm
    refine ⟨[⟨m, hmi⟩], ?_⟩
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact ringToDilatationFunctor_map_frac intPolyMaMulticenter () hm
  · rintro A₀ B₀ D₀ f₁ f₂ ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩
    refine ⟨l₂ ++ l₁, ?_⟩
    rw [Functor.map_comp, SingleObj.comp_as_mul, hl₁, hl₂, List.map_append, List.prod_append]

private theorem two_dvd_coeff_zero_of_mem_ideal {p : Polynomial ℤ}
    (hp : p ∈ intPolyMaMulticenter.ideal ()) : (2 : ℤ) ∣ p.coeff 0 := by
  rw [show intPolyMaMulticenter.ideal () = Ideal.span {2, Polynomial.X} from rfl,
    Ideal.mem_span_pair] at hp
  rcases hp with ⟨a, b, rfl⟩
  simp only [Polynomial.coeff_add, Polynomial.mul_coeff_zero,
    Polynomial.coeff_ofNat_zero, Polynomial.coeff_X_zero, mul_zero, add_zero]
  exact dvd_mul_left (2 : ℤ) _

private theorem list_prod_fracSingle_eq (l : List (intPolyMaMulticenter.ideal ())) :
    ∃ hmem : (l.map Subtype.val).prod ∈
        intPolyMaMulticenter.prodLargeIdealPower (Finsupp.single () l.length),
      (l.map fun m ↦ RingTheory.Multicenter.Dilatation.fracSingle intPolyMaMulticenter () m.1
        (intPolyMaMulticenter.mem_largeIdeal_of_mem_ideal m.2)).prod =
        RingTheory.Multicenter.Dilatation.frac intPolyMaMulticenter (Finsupp.single () l.length)
          (l.map Subtype.val).prod hmem := by
  induction l with
  | nil =>
    refine ⟨by simp [RingTheory.Multicenter.prodLargeIdealPower_zero], ?_⟩
    simp [RingTheory.Multicenter.Dilatation.frac_one]
  | cons m t ih =>
    rcases ih with ⟨ht_mem, ht_eq⟩
    have hm_mem : m.1 ∈ intPolyMaMulticenter.prodLargeIdealPower (Finsupp.single () 1) := by
      rw [RingTheory.Multicenter.prodLargeIdealPower_single, pow_one]
      exact intPolyMaMulticenter.mem_largeIdeal_of_mem_ideal m.2
    have hprod_mem : (m.1 * (t.map Subtype.val).prod) ∈
        intPolyMaMulticenter.prodLargeIdealPower (Finsupp.single () (t.length + 1)) := by
      have h := intPolyMaMulticenter.mul_mem_prodLargeIdealPower_add hm_mem ht_mem
      rwa [← Finsupp.single_add, add_comm 1 t.length] at h
    refine ⟨hprod_mem, ?_⟩
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [ht_eq, RingTheory.Multicenter.Dilatation.fracSingle_def,
      RingTheory.Multicenter.Dilatation.frac_mul]
    exact RingTheory.Multicenter.Dilatation.frac_sound _ _ 0 (by
      rw [← Finsupp.single_add, add_comm 1 t.length])

private theorem poly_natDegree_eq_one_eq {m : Polynomial ℤ} (hm : m.natDegree = 1) :
    m = Polynomial.C (m.coeff 0) + Polynomial.C (m.coeff 1) * Polynomial.X := by
  refine (Polynomial.ext_iff_natDegree_le hm.le ?_).mpr fun i hi ↦ ?_
  · exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by
      calc
        (Polynomial.C (m.coeff 1) * Polynomial.X).natDegree
            ≤ (Polynomial.C (m.coeff 1)).natDegree + Polynomial.X.natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ 1 := by simp))
  · rcases i with _ | _ | i
    · simp
    · rw [show (0 + 1 : ℕ) = 1 from rfl, Polynomial.coeff_add,
        Polynomial.coeff_C_of_ne_zero (by omega), zero_add,
        Polynomial.coeff_mul_X, Polynomial.coeff_C_zero]
    · omega

private theorem natDegree_list_prod_of_ne_zero (l : List (Polynomial ℤ))
    (hl : ∀ p ∈ l, p ≠ 0) : l.prod.natDegree = (l.map Polynomial.natDegree).sum := by
  induction l with
  | nil => simp
  | cons p t ih =>
    have hp0 : p ≠ 0 := hl p (by simp)
    have ht_ne : ∀ q ∈ t, q ≠ 0 := fun q hq ↦ hl q (by simp [hq])
    have ht0 : t.prod ≠ 0 := fun h ↦ ht_ne 0 (List.prod_eq_zero_iff.mp h) rfl
    simp only [List.prod_cons, List.map_cons, List.sum_cons, Polynomial.natDegree_mul hp0 ht0,
      ih ht_ne]

private theorem two_pow_dvd_of_no_deg_one (l : List (intPolyMaMulticenter.ideal ()))
    (hsum : (l.map fun m ↦ m.1.natDegree).sum = 2)
    (hno1 : ∀ m ∈ l, m.1.natDegree ≠ 1) :
    (2 : Polynomial ℤ) ^ (l.length - 1) ∣ (l.map Subtype.val).prod := by
  induction l with
  | nil => simp at hsum
  | cons m t ih =>
    have hm1 : m.1.natDegree ≠ 1 := hno1 m (by simp)
    have hsum' : m.1.natDegree + (t.map fun q ↦ q.1.natDegree).sum = 2 := by
      simpa using hsum
    rcases Nat.eq_zero_or_pos m.1.natDegree with hm0 | hmpos
    · have hm_eq : m.1 = Polynomial.C (m.1.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hm0
      rcases two_dvd_coeff_zero_of_mem_ideal m.2 with ⟨c, hc⟩
      have h2m : (2 : Polynomial ℤ) ∣ m.1 := ⟨Polynomial.C c, by rw [hm_eq, hc, map_mul]; simp⟩
      have iht := ih (by omega) fun q hq ↦ hno1 q (by simp [hq])
      rcases t with _ | ⟨q₀, t₀⟩
      · simp at hsum'
        omega
      · simp only [List.length_cons, Nat.add_sub_cancel] at iht ⊢
        rw [List.map_cons, List.prod_cons, pow_succ]
        exact (mul_dvd_mul iht h2m).trans (by rw [mul_comm])
    · have htsum0 : (t.map fun q ↦ q.1.natDegree).sum = 0 := by omega
      have ht_dvd : (2 : Polynomial ℤ) ^ t.length ∣ (t.map Subtype.val).prod := by
        clear hsum hsum' hno1 ih hm1 hmpos
        induction t with
        | nil => simp
        | cons q t' iht' =>
          have hq0 : q.1.natDegree = 0 := by
            simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at htsum0
            exact htsum0.1
          have htsum0' : (t'.map fun r ↦ r.1.natDegree).sum = 0 := by
            simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at htsum0
            exact htsum0.2
          have hq_eq : q.1 = Polynomial.C (q.1.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq0
          rcases two_dvd_coeff_zero_of_mem_ideal q.2 with ⟨c, hc⟩
          have h2q : (2 : Polynomial ℤ) ∣ q.1 := ⟨Polynomial.C c, by rw [hq_eq, hc, map_mul]; simp⟩
          simp only [List.length_cons, pow_succ, List.map_cons, List.prod_cons]
          exact (mul_dvd_mul (iht' htsum0') h2q).trans (by rw [mul_comm])
      simp only [List.length_cons, Nat.add_sub_cancel, List.map_cons, List.prod_cons]
      exact dvd_mul_of_dvd_right ht_dvd _

/-- `intPolyTargetElem = (X / 2)^2 + 1` is not in the image of
`ringToDilatationFunctor intPolyMaMulticenter`. -/
theorem intPolyTargetElem_notMem_range_ringToDilatationFunctor :
    ∀ {X Y : Dilatation (ringCenter intPolyMaMulticenter)} (f : X ⟶ Y),
      (ringToDilatationFunctor intPolyMaMulticenter).map f ≠ intPolyTargetElem := by
  intro X Y f hfx
  obtain ⟨l, hl⟩ := intPoly_exists_list_rep f
  obtain ⟨ht_mem, htarget⟩ := intPolyTargetElem_eq_frac
  obtain ⟨hl_mem, hl_eq⟩ := list_prod_fracSingle_eq l
  rw [hl, hl_eq, htarget, RingTheory.Multicenter.Dilatation.frac_eq_iff] at hfx
  rcases hfx with ⟨κ, hκ⟩
  rw [RingTheory.Multicenter.familyPow_add, RingTheory.Multicenter.familyPow_add,
    RingTheory.Multicenter.familyPow_single, RingTheory.Multicenter.familyPow_single] at hκ
  have h2κ : (2 : Polynomial ℤ) ^ κ () ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpoly : (4 : Polynomial ℤ) * (l.map Subtype.val).prod =
      (2 : Polynomial ℤ) ^ l.length * (Polynomial.X ^ 2 + 4) := by
    apply mul_left_cancel₀ h2κ
    have hκ_eq : κ = Finsupp.single () (κ ()) := by
      ext
      simp
    rw [hκ_eq, RingTheory.Multicenter.familyPow_single] at hκ
    change (2 : Polynomial ℤ) ^ κ () * (4 * (l.map Subtype.val).prod) =
      (2 : Polynomial ℤ) ^ κ () * ((2 : Polynomial ℤ) ^ l.length * (Polynomial.X ^ 2 + 4))
    have hκ' : (2 : Polynomial ℤ) ^ κ () * (2 : Polynomial ℤ) ^ 2 * (l.map Subtype.val).prod =
        (2 : Polynomial ℤ) ^ κ () * (2 : Polynomial ℤ) ^ l.length * (Polynomial.X ^ 2 + 4) := hκ
    rw [show (2 : Polynomial ℤ) ^ 2 = 4 from by norm_num, mul_assoc, mul_assoc] at hκ'
    exact hκ'
  have hcoeff0 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) hpoly
  have hprod_ne : ∀ m ∈ l, m.1 ≠ 0 := by
    intro m hm hm0
    have hprod0 : (l.map Subtype.val).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨m, hm, hm0⟩)
    rw [hprod0, mul_zero, Polynomial.coeff_zero] at hcoeff0
    have hlhs0 : ((2 : Polynomial ℤ) ^ l.length * (Polynomial.X ^ 2 + 4)).coeff 0 =
        (2 : ℤ) ^ l.length * 4 := by
      rw [show (2 : Polynomial ℤ) ^ l.length = Polynomial.C ((2 : ℤ) ^ l.length) by
          rw [map_pow]; simp,
        Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        show (4 : Polynomial ℤ) = Polynomial.C 4 by simp, Polynomial.coeff_C_zero]
      simp
    rw [hlhs0] at hcoeff0
    have hpos : (0 : ℤ) < (2 : ℤ) ^ l.length * 4 := by positivity
    linarith
  have h4_deg : (4 : Polynomial ℤ).natDegree = 0 := by
    rw [show (4 : Polynomial ℤ) = Polynomial.C 4 by simp]
    exact Polynomial.natDegree_C 4
  have hx2_deg : (Polynomial.X ^ 2 + (4 : Polynomial ℤ)).natDegree = 2 := by
    rw [show (4 : Polynomial ℤ) = Polynomial.C 4 by simp, Polynomial.natDegree_add_C]
    simp
  have hlen_pos : 0 < l.length := by
    rcases l with _ | _
    · simp only [List.length_nil, pow_zero, one_mul, List.map_nil, List.prod_nil,
        mul_one] at hpoly
      have hdeg := congrArg Polynomial.natDegree hpoly
      rw [h4_deg, hx2_deg] at hdeg
      omega
    · simp
  have hdeg : (l.map fun m ↦ m.1.natDegree).sum = 2 := by
    have hnd := congrArg Polynomial.natDegree hpoly
    have hprod_deg := natDegree_list_prod_of_ne_zero (l.map Subtype.val) (by
      rintro p hp
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
      exact hprod_ne m hm)
    simp only [List.map_map, Function.comp_def] at hprod_deg
    have h4prod_ne : (l.map Subtype.val).prod ≠ 0 := fun h ↦ by
      obtain ⟨m, hm, hm0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h)
      exact hprod_ne m hm hm0
    have h4_ne : (4 : Polynomial ℤ) ≠ 0 := by norm_num
    have h2l_ne : (2 : Polynomial ℤ) ^ l.length ≠ 0 := pow_ne_zero _ (by norm_num)
    have hx2_ne : (Polynomial.X ^ 2 + (4 : Polynomial ℤ)) ≠ 0 := fun h ↦ by
      have := congrArg (fun p : Polynomial ℤ ↦ p.coeff 2) h
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self,
        show (4 : Polynomial ℤ) = Polynomial.C 4 by simp,
        Polynomial.coeff_C_of_ne_zero (by norm_num), Polynomial.coeff_zero] at this
      norm_num at this
    have h2l_deg : ((2 : Polynomial ℤ) ^ l.length).natDegree = 0 := by
      rw [Polynomial.natDegree_pow, show (2 : Polynomial ℤ) = Polynomial.C 2 by simp,
        Polynomial.natDegree_C, mul_zero]
    rw [Polynomial.natDegree_mul h4_ne h4prod_ne, Polynomial.natDegree_mul h2l_ne hx2_ne,
      hprod_deg, h4_deg, h2l_deg, hx2_deg, zero_add, zero_add] at hnd
    exact hnd
  by_cases h1 : ∃ m ∈ l, m.1.natDegree = 1
  · rcases h1 with ⟨m, hm, hm1⟩
    have hc1_ne : m.1.coeff 1 ≠ 0 := by
      rw [← hm1, Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr (hprod_ne m hm)
    let r : ℚ := -(m.1.coeff 0 : ℚ) / (m.1.coeff 1 : ℚ)
    have hev := congrArg (Polynomial.eval₂ (Int.castRingHom ℚ) r) hpoly
    have hq1 : (m.1.coeff 1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc1_ne
    have hm_eval : Polynomial.eval₂ (Int.castRingHom ℚ) r m.1 = 0 := by
      rw [poly_natDegree_eq_one_eq hm1, Polynomial.eval₂_add, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X]
      change (m.1.coeff 0 : ℚ) + (m.1.coeff 1 : ℚ) * r = 0
      dsimp only [r]
      rw [mul_div_cancel₀ _ hq1]
      ring
    have hprod_eval : Polynomial.eval₂ (Int.castRingHom ℚ) r (l.map Subtype.val).prod = 0 := by
      rw [Polynomial.eval₂_list_prod]
      exact List.prod_eq_zero (List.mem_map.mpr ⟨m.1, List.mem_map.mpr ⟨m, hm, rfl⟩, hm_eval⟩)
    rw [Polynomial.eval₂_mul, hprod_eval, mul_zero, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      show (2 : Polynomial ℤ) = ((2 : ℕ) : Polynomial ℤ) from rfl,
      show (4 : Polynomial ℤ) = ((4 : ℕ) : Polynomial ℤ) from rfl,
      Polynomial.eval₂_natCast, Polynomial.eval₂_natCast] at hev
    simp only [Nat.cast_ofNat] at hev
    have hpos : (0 : ℚ) < (2 : ℚ) ^ l.length * (r ^ 2 + 4) := by positivity
    linarith
  · have hno1 : ∀ m ∈ l, m.1.natDegree ≠ 1 := fun m hm hm1 ↦ h1 ⟨m, hm, hm1⟩
    rcases two_pow_dvd_of_no_deg_one l hdeg hno1 with ⟨q, hq⟩
    have hdvd2 : (2 : Polynomial ℤ) ^ (l.length + 1) ∣
        (2 : Polynomial ℤ) ^ l.length * (Polynomial.X ^ 2 + 4) := by
      refine ⟨q, ?_⟩
      rw [← hpoly, hq, show (4 : Polynomial ℤ) = 2 ^ 2 from by norm_num, ← mul_assoc, ← pow_add,
        show 2 + (l.length - 1) = l.length + 1 from by omega]
    rcases hdvd2 with ⟨s, hs⟩
    have hcoeff2 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 2) hs
    have hlhs2 : ((2 : Polynomial ℤ) ^ l.length * (Polynomial.X ^ 2 + 4)).coeff 2 =
        (2 : ℤ) ^ l.length := by
      rw [show (2 : Polynomial ℤ) ^ l.length = Polynomial.C ((2 : ℤ) ^ l.length) by
          rw [map_pow]; simp,
        Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        show (4 : Polynomial ℤ) = Polynomial.C 4 by simp,
        Polynomial.coeff_C_of_ne_zero (by norm_num)]
      simp
    have hrhs2 : ((2 : Polynomial ℤ) ^ (l.length + 1) * s).coeff 2 =
        (2 : ℤ) ^ l.length * (2 * s.coeff 2) := by
      rw [show (2 : Polynomial ℤ) ^ (l.length + 1) = Polynomial.C ((2 : ℤ) ^ (l.length + 1)) by
          rw [map_pow]; simp,
        Polynomial.coeff_C_mul, pow_succ']
      ring
    rw [hlhs2, hrhs2] at hcoeff2
    have h1eq : (1 : ℤ) = 2 * s.coeff 2 := by
      apply mul_left_cancel₀ (pow_ne_zero l.length (by norm_num : (2 : ℤ) ≠ 0))
      simpa only [mul_one] using hcoeff2
    omega

/-- Case-2 refutation of Proposition `\ref{Ma}`: `ringToDilatationFunctor` is not full on
`intPolyMaMulticenter`. -/
theorem not_full_ringToDilatationFunctor_intPoly :
    ¬ (ringToDilatationFunctor intPolyMaMulticenter).Full := by
  intro hfull
  obtain ⟨f, hf⟩ := hfull.map_surjective
    (X := Dilatation.mkObj _ (SingleObj.star (Polynomial ℤ)))
    (Y := Dilatation.mkObj _ (SingleObj.star (Polynomial ℤ)))
    intPolyTargetElem
  exact intPolyTargetElem_notMem_range_ringToDilatationFunctor f hf

/-- Strengthened Case-2 refutation of Proposition `\ref{Ma}`: no functor `F` out of
`Dilatation (ringCenter intPolyMaMulticenter)` commuting up to natural isomorphism with the
canonical functors from `SingleObj (Polynomial ℤ)` can be full. -/
theorem not_exists_full_functor_over_intPoly
    (F : Dilatation (ringCenter intPolyMaMulticenter) ⥤
      SingleObj intPolyMaMulticenter.Dilatation)
    (hIso : Nonempty
      (Dilatation.theta (ringCenter intPolyMaMulticenter) ⋙ F ≅
      SingleObj.mapHom (Polynomial ℤ) intPolyMaMulticenter.Dilatation
        (algebraMap (Polynomial ℤ) intPolyMaMulticenter.Dilatation).toMonoidHom)) :
    ¬ F.Full := by
  rcases hIso with ⟨α⟩
  have hStrict : Dilatation.theta (ringCenter intPolyMaMulticenter) ⋙ F =
      SingleObj.mapHom (Polynomial ℤ) intPolyMaMulticenter.Dilatation
        (algebraMap (Polynomial ℤ) intPolyMaMulticenter.Dilatation).toMonoidHom := by
    refine CategoryTheory.Functor.ext (fun X ↦ by cases X; rfl) fun X Y a ↦ ?_
    cases X; cases Y
    have hnat := α.hom.naturality a
    have hcomm : α.hom.app PUnit.unit ≫
        (SingleObj.mapHom (Polynomial ℤ) intPolyMaMulticenter.Dilatation
          (algebraMap (Polynomial ℤ) intPolyMaMulticenter.Dilatation).toMonoidHom).map a =
        (SingleObj.mapHom (Polynomial ℤ) intPolyMaMulticenter.Dilatation
          (algebraMap (Polynomial ℤ) intPolyMaMulticenter.Dilatation).toMonoidHom).map a ≫
        α.hom.app PUnit.unit := by
      let x : intPolyMaMulticenter.Dilatation := α.hom.app PUnit.unit
      let y : intPolyMaMulticenter.Dilatation :=
        (SingleObj.mapHom (Polynomial ℤ) intPolyMaMulticenter.Dilatation
          (algebraMap (Polynomial ℤ) intPolyMaMulticenter.Dilatation).toMonoidHom).map a
      exact mul_comm y x
    rw [hcomm] at hnat
    have hcancel := (cancel_mono (α.hom.app PUnit.unit)).mp hnat
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hcancel
  have huniq : F = ringToDilatationFunctor intPolyMaMulticenter :=
    (prop_uni_existsUnique (ringCenter intPolyMaMulticenter)
      { obj := SingleObj intPolyMaMulticenter.Dilatation
        functor := SingleObj.mapHom (Polynomial ℤ) intPolyMaMulticenter.Dilatation
          (algebraMap (Polynomial ℤ) intPolyMaMulticenter.Dilatation).toMonoidHom
        reg := isRegOver_ringAlgebraMap intPolyMaMulticenter }
      (dilatationExcProp_ringAlgebraMap intPolyMaMulticenter)).unique hStrict
      (theta_comp_ringToDilatationFunctor intPolyMaMulticenter)
  rw [huniq]
  exact not_full_ringToDilatationFunctor_intPoly

/-- There is no equivalence of categories between `Dilatation (ringCenter intPolyMaMulticenter)`
and `SingleObj intPolyMaMulticenter.Dilatation` commuting even up to natural isomorphism with
the canonical functors from `SingleObj (Polynomial ℤ)`. -/
theorem not_exists_equiv_over_intPoly :
    ¬ ∃ E : Dilatation (ringCenter intPolyMaMulticenter) ≌
        SingleObj intPolyMaMulticenter.Dilatation,
      Nonempty
        (Dilatation.theta (ringCenter intPolyMaMulticenter) ⋙ E.functor ≅
        SingleObj.mapHom (Polynomial ℤ) intPolyMaMulticenter.Dilatation
          (algebraMap (Polynomial ℤ) intPolyMaMulticenter.Dilatation).toMonoidHom) := by
  rintro ⟨E, hIso⟩
  exact not_exists_full_functor_over_intPoly E.functor hIso inferInstance

end SemiringRefutation

section PreadditiveRemark

private def sHom (A : Type*) (a : A) : SingleObj.star A ⟶ SingleObj.star A := a

/-- Section 5.0.4 remark (`Dil_Cat_12112024arxiv.tex:939-941`):
`Dilatation (ringCenter intPolyMaMulticenter)` admits no `Preadditive` structure for which
`Dilatation.theta` is additive. -/
theorem not_exists_preadditive_additive_theta_intPoly :
    ¬ ∃ (_ : Preadditive (Dilatation (ringCenter intPolyMaMulticenter))),
      (Dilatation.theta (ringCenter intPolyMaMulticenter)).Additive := by
  rintro ⟨hPre, hAdd⟩
  let MC := ringCenter intPolyMaMulticenter
  let θ := Dilatation.theta MC
  let Φ := ringToDilatationFunctor intPolyMaMulticenter
  have hnX : MC.sieve () (sHom (Polynomial ℤ) Polynomial.X) :=
    intPolyMaMulticenter.mem_largeIdeal_of_mem_ideal x_mem_intPolyMa_ideal
  let b : θ.obj (SingleObj.star (Polynomial ℤ)) ⟶ θ.obj (SingleObj.star (Polynomial ℤ)) :=
    Dilatation.frac MC () (sHom (Polynomial ℤ) Polynomial.X) hnX
  let m : θ.obj (SingleObj.star (Polynomial ℤ)) ⟶ θ.obj (SingleObj.star (Polynomial ℤ)) :=
    (b ≫ b) + 𝟙 (θ.obj (SingleObj.star (Polynomial ℤ)))
  have hb2 : b ≫ θ.map (sHom (Polynomial ℤ) 2) = θ.map (sHom (Polynomial ℤ) Polynomial.X) := by
    change Dilatation.frac MC () (sHom (Polynomial ℤ) Polynomial.X) hnX ≫
        Dilatation.ofHom MC (sHom (Polynomial ℤ) 2) =
      Dilatation.ofHom MC (sHom (Polynomial ℤ) Polynomial.X)
    exact Dilatation.frac_comp_ofHom MC () (sHom (Polynomial ℤ) Polynomial.X) hnX
  have hm4 : m ≫ θ.map (sHom (Polynomial ℤ) 4) =
      θ.map (sHom (Polynomial ℤ) (Polynomial.X ^ 2 + 4)) := by
    have h4mul : θ.map (sHom (Polynomial ℤ) 4) =
        θ.map (sHom (Polynomial ℤ) 2) ≫ θ.map (sHom (Polynomial ℤ) 2) := by
      rw [← θ.map_comp]
      congr 1
      change (4 : Polynomial ℤ) = 2 * 2
      norm_num
    have hcomm : θ.map (sHom (Polynomial ℤ) Polynomial.X) ≫ θ.map (sHom (Polynomial ℤ) 2) =
        θ.map (sHom (Polynomial ℤ) 2) ≫ θ.map (sHom (Polynomial ℤ) Polynomial.X) := by
      rw [← θ.map_comp, ← θ.map_comp]
      congr 1
      exact mul_comm (2 : Polynomial ℤ) Polynomial.X
    have hX2 : θ.map (sHom (Polynomial ℤ) Polynomial.X) ≫
        θ.map (sHom (Polynomial ℤ) Polynomial.X) =
        θ.map (sHom (Polynomial ℤ) (Polynomial.X ^ 2)) := by
      rw [← θ.map_comp]
      congr 1
      exact (pow_two Polynomial.X).symm
    have hadd_hom : sHom (Polynomial ℤ) (Polynomial.X ^ 2 + 4) =
        sHom (Polynomial ℤ) (Polynomial.X ^ 2) + sHom (Polynomial ℤ) 4 := rfl
    calc
      m ≫ θ.map (sHom (Polynomial ℤ) 4)
          = (b ≫ b) ≫ θ.map (sHom (Polynomial ℤ) 4) +
              𝟙 (θ.obj (SingleObj.star (Polynomial ℤ))) ≫ θ.map (sHom (Polynomial ℤ) 4) :=
            Preadditive.add_comp _ _ _ _ _ _
      _ = (b ≫ (b ≫ θ.map (sHom (Polynomial ℤ) 2)) ≫ θ.map (sHom (Polynomial ℤ) 2)) +
            θ.map (sHom (Polynomial ℤ) 4) := by
            rw [h4mul, Category.id_comp]
            simp only [Category.assoc]
      _ = θ.map (sHom (Polynomial ℤ) (Polynomial.X ^ 2)) + θ.map (sHom (Polynomial ℤ) 4) := by
            rw [hb2, hcomm, ← Category.assoc, hb2, hX2]
      _ = θ.map (sHom (Polynomial ℤ) (Polynomial.X ^ 2 + 4)) := by
            rw [hadd_hom, θ.map_add]
  have hΦeq := congrArg Φ.map hm4
  rw [Functor.map_comp] at hΦeq
  have hθ : ∀ x : Polynomial ℤ,
      Φ.map (θ.map (sHom (Polynomial ℤ) x)) =
        algebraMap (Polynomial ℤ) intPolyMaMulticenter.Dilatation x := fun x ↦ by
    dsimp only [θ, Φ, MC]
    have h := Functor.congr_hom (theta_comp_ringToDilatationFunctor intPolyMaMulticenter)
      (sHom (Polynomial ℤ) x)
    simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id] at h
    exact h
  rw [SingleObj.comp_as_mul, hθ 4, hθ (Polynomial.X ^ 2 + 4)] at hΦeq
  exact intPolyTargetElem_notMem_range_ringToDilatationFunctor m
    (isRegular_four_intPoly.left (hΦeq.trans four_mul_intPolyTargetElem.symm))

end PreadditiveRemark

end Papers.arxiv_2305_11303
