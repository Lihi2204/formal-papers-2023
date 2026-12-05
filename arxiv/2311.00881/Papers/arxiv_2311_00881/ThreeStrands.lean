module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Anisimov, G. A. Kameneva, V. V.
   Vershinin, "On the generating function and growth of the positive singular braid monoid",
   arXiv:2311.00881, https://arxiv.org/abs/2311.00881, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107641. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.SemiringRational
public import Papers.arxiv_2311_00881.Defs
public import Papers.arxiv_2311_00881.GrowthAnalysis

import Papers.arxiv_2311_00881.ComplementedMonoid

/-!
# Generating Function, Greedy Cells, and Growth of the 3-Strand Positive Singular Braid Monoid

This module formalizes the exact rational generating function, right-greedy normal-form cell
decomposition, linear generating-series system, recurrences, length-$2$ enumeration, and
exponential growth rate of the $3$-strand positive singular braid monoid $SB_3^+$.

## Main declarations

- **Greedy cells, canonical right factors, and predecessor table (`SB3Cell`)**:
  - `Papers.arxiv_2311_00881.SB3Cell`, `Papers.arxiv_2311_00881.sb3Factor`,
    `Papers.arxiv_2311_00881.sb3FactorLen`, `Papers.arxiv_2311_00881.wordLen_sb3Factor`,
    `Papers.arxiv_2311_00881.sb3Pred`.
  - `Papers.arxiv_2311_00881.sb3MemCell`, `Papers.arxiv_2311_00881.sb3MemCell_disjoint`,
    `Papers.arxiv_2311_00881.existsUnique_sb3MemCell`, `Papers.arxiv_2311_00881.sb3CellOf`,
    `Papers.arxiv_2311_00881.sb3MemCell_sb3CellOf`, `Papers.arxiv_2311_00881.sb3CellOf_eq_iff`,
    `Papers.arxiv_2311_00881.sb3MemCell_iff_exists_pred`.

## Source correspondence

Corresponds to Subsection 3.2 (Table 1 and the right-greedy normal-form cell partition $M_3^j$
and predecessor sets $\mathrm{Pred}(g_i)$ for $SB_3^+$) of A. L. Anisimov, G. A. Kameneva, and
V. V. Vershinin, *On the generating function and growth of the positive singular braid monoid*
(`arXiv:2311.00881`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_00881

/-! ### Private 4-generator complemented presentation and right-divisibility calculus -/

section PrivateComplementedSB3

private def sb3Comp : Gen 3 → Gen 3 → Option (List (Gen 3))
  | .sigma 0, .sigma 0 | .sigma 1, .sigma 1 | .sing 0, .sing 0 | .sing 1, .sing 1 => some []
  | .sigma 0, .sigma 1 | .sing 0, .sigma 1 => some [.sigma 1, .sigma 0]
  | .sigma 1, .sigma 0 | .sing 1, .sigma 0 => some [.sigma 0, .sigma 1]
  | .sing 0, .sigma 0 => some [.sigma 0]
  | .sigma 0, .sing 0 => some [.sing 0]
  | .sing 1, .sigma 1 => some [.sigma 1]
  | .sigma 1, .sing 1 => some [.sing 1]
  | .sigma 0, .sing 1 => some [.sigma 1, .sing 0]
  | .sigma 1, .sing 0 => some [.sigma 0, .sing 1]
  | .sing 0, .sing 1 | .sing 1, .sing 0 => none

private def sb3CompPres : Complemented.ComplementPresentation (Gen 3) where
  comp := sb3Comp
  comp_self a := by rcases a with i | i <;> fin_cases i <;> rfl
  isSome_comm a b := by
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;> decide
  length_comm {a b u v} hu hv := by
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
      cases hu <;> cases hv <;> rfl
  ne_nil_of_ne {a b u} hne hu := by
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;> cases hu
    all_goals first | exact (hne rfl).elim | decide

private lemma sb3_sigma010 :
    sigma (n := 3) 0 * sigma 1 * sigma 0 = sigma 1 * sigma 0 * sigma 1 :=
  sigma_braid (n := 3) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Or.inl rfl)

private lemma sb3_mixed01 :
    sigma (n := 3) 0 * sigma 1 * sing 0 = sing 1 * sigma 0 * sigma 1 :=
  sigma_sigma_sing (n := 3) (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl

private lemma sb3_mixed10 :
    sigma (n := 3) 1 * sigma 0 * sing 1 = sing 0 * sigma 1 * sigma 0 :=
  sigma_succ_sigma_sing (n := 3) (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl

private lemma sb3_comm0 : sing (n := 3) 0 * sigma 0 = sigma 0 * sing 0 :=
  sing_mul_sigma_self (n := 3) (0 : Fin 2)

private lemma sb3_comm1 : sing (n := 3) 1 * sigma 1 = sigma 1 * sing 1 :=
  sing_mul_sigma_self (n := 3) (1 : Fin 2)

private lemma fin2_zero : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
private lemma fin2_one : (⟨1, by decide⟩ : Fin 2) = 1 := rfl

private def sb3CompToPos : sb3CompPres.Presented →* PositiveSingularBraidMonoid 3 :=
  sb3CompPres.lift (ofGen (n := 3)) fun {a b u v} hu hv ↦ by
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
      cases hu <;> cases hv
    all_goals simp only [List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, mul_one,
      ofGen_sigma, ofGen_sing, fin2_zero, fin2_one, ← mul_assoc]
    exacts [sb3_sigma010, sb3_sigma010.symm, sb3_comm0.symm, sb3_mixed01, sb3_mixed10,
      sb3_comm1.symm, sb3_comm0, sb3_mixed10.symm, sb3_mixed01.symm, sb3_comm1]

private def sb3PosToComp : PositiveSingularBraidMonoid 3 →* sb3CompPres.Presented :=
  (PresentedMonoid.lift (fun g : Gen 3 ↦ sb3CompPres.gen g) fun x y hxy ↦ by
    cases hxy with
    | braid =>
      simpa [FreeMonoid.lift_ofList, mul_assoc] using
        sb3CompPres.gen_mul_ofWord_comp (a := .sigma 1) (b := .sigma 0) rfl rfl
    | mixed_01 =>
      simpa [FreeMonoid.lift_ofList, mul_assoc] using
        sb3CompPres.gen_mul_ofWord_comp (a := .sing 1) (b := .sigma 0) rfl rfl
    | mixed_10 =>
      simpa [FreeMonoid.lift_ofList, mul_assoc] using
        sb3CompPres.gen_mul_ofWord_comp (a := .sing 0) (b := .sigma 1) rfl rfl
    | comm_0 =>
      simpa [FreeMonoid.lift_ofList] using
        sb3CompPres.gen_mul_ofWord_comp (a := .sing 0) (b := .sigma 0) rfl rfl
    | comm_1 =>
      simpa [FreeMonoid.lift_ofList] using
        sb3CompPres.gen_mul_ofWord_comp (a := .sing 1) (b := .sigma 1) rfl rfl).comp
    sb3PresentationEquiv.symm.toMonoidHom

private def sb3CompEquiv : sb3CompPres.Presented ≃* PositiveSingularBraidMonoid 3 where
  toFun := sb3CompToPos
  invFun := sb3PosToComp
  left_inv x := DFunLike.congr_fun
    (sb3CompPres.hom_ext (φ := sb3PosToComp.comp sb3CompToPos) (ψ := MonoidHom.id _)
      fun s ↦ by rcases s with i | i <;> fin_cases i <;> rfl) x
  right_inv x := DFunLike.congr_fun
    (hom_ext (φ := sb3CompToPos.comp sb3PosToComp) (ψ := MonoidHom.id _)
      (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)) x
  map_mul' := sb3CompToPos.map_mul

private def countPeaks : List (Bool × Gen 3) → ℕ
  | (false, _) :: (true, b) :: rest => 1 + countPeaks ((true, b) :: rest)
  | _ :: rest => countPeaks rest
  | [] => 0

private def stepOpt : List (Bool × Gen 3) → Option (List (Bool × Gen 3))
  | (false, a) :: (true, b) :: rest =>
      match sb3Comp a b, sb3Comp b a with
      | some u, some v => some (u.map (true, ·) ++ v.reverse.map (false, ·) ++ rest)
      | _, _ => none
  | x :: rest => (stepOpt rest).map (x :: ·)
  | [] => none

@[simp] private lemma countPeaks_nil : countPeaks [] = 0 := rfl
@[simp] private lemma countPeaks_true (g : Gen 3) (rest : List (Bool × Gen 3)) :
    countPeaks ((true, g) :: rest) = countPeaks rest := rfl
@[simp] private lemma countPeaks_false_single (g : Gen 3) : countPeaks [(false, g)] = 0 := rfl
@[simp] private lemma countPeaks_false_false (a b : Gen 3) (rest : List (Bool × Gen 3)) :
    countPeaks ((false, a) :: (false, b) :: rest) = countPeaks ((false, b) :: rest) := rfl
@[simp] private lemma countPeaks_false_true (a b : Gen 3) (rest : List (Bool × Gen 3)) :
    countPeaks ((false, a) :: (true, b) :: rest) = 1 + countPeaks ((true, b) :: rest) := rfl

private lemma stepOpt_true (g : Gen 3) (rest : List (Bool × Gen 3)) :
    stepOpt ((true, g) :: rest) = (stepOpt rest).map ((true, g) :: ·) := rfl
private lemma stepOpt_false_false (a b : Gen 3) (rest : List (Bool × Gen 3)) :
    stepOpt ((false, a) :: (false, b) :: rest) =
      (stepOpt ((false, b) :: rest)).map ((false, a) :: ·) := rfl
private lemma stepOpt_false_true (a b : Gen 3) (rest : List (Bool × Gen 3)) :
    stepOpt ((false, a) :: (true, b) :: rest) =
      match sb3Comp a b, sb3Comp b a with
      | some u, some v => some (u.map (true, ·) ++ v.reverse.map (false, ·) ++ rest)
      | _, _ => none := rfl

private lemma countPeaks_pos_of_peak (pre suf : List (Bool × Gen 3)) (a b : Gen 3) :
    1 ≤ countPeaks (pre ++ [(false, a), (true, b)] ++ suf) := by
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  induction pre with
  | nil => simp
  | cons x pre ih =>
    rcases x with ⟨sx, gx⟩
    cases sx with
    | true => simpa using ih
    | false =>
      cases pre with
      | nil => exact ih
      | cons y pre' =>
        rcases y with ⟨sy, gy⟩
        cases sy with
        | false => exact ih
        | true => simp only [List.cons_append, countPeaks_false_true]; omega

private lemma not_revStep_of_countPeaks_zero {w w' : List (Bool × Gen 3)}
    (h0 : countPeaks w = 0) (hs : sb3CompPres.RevStep w w') : False := by
  cases hs with
  | mk pre suf a b _ _ _ _ =>
    have hge := countPeaks_pos_of_peak pre suf a b
    omega

private lemma stepOpt_eq_of_revStep {w w' : List (Bool × Gen 3)}
    (h : sb3CompPres.RevStep w w') (hp : countPeaks w ≤ 1) :
    stepOpt w = some w' := by
  cases h with
  | mk pre suf a b u v hu hv =>
    have hc1 : sb3Comp a b = some u := hu
    have hc2 : sb3Comp b a = some v := hv
    induction pre with
    | nil =>
      change stepOpt ((false, a) :: (true, b) :: suf) =
        some (u.map (true, ·) ++ v.reverse.map (false, ·) ++ suf)
      rw [stepOpt_false_true, hc1, hc2]
    | cons x pre ih =>
      rcases x with ⟨sx, gx⟩
      cases sx with
      | true =>
        have hp' : countPeaks (pre ++ [(false, a), (true, b)] ++ suf) ≤ 1 := by
          simpa [List.append_assoc] using hp
        change stepOpt ((true, gx) :: (pre ++ [(false, a), (true, b)] ++ suf)) =
          some ((true, gx) :: (pre ++ u.map (true, ·) ++ v.reverse.map (false, ·) ++ suf))
        rw [stepOpt_true, ih hp']
        rfl
      | false =>
        cases pre with
        | nil =>
          have hp' : countPeaks ([] ++ [(false, a), (true, b)] ++ suf) ≤ 1 := by
            simpa [List.append_assoc] using hp
          change stepOpt ((false, gx) :: (false, a) :: (true, b) :: suf) =
            some ((false, gx) :: ([] ++ u.map (true, ·) ++ v.reverse.map (false, ·) ++ suf))
          rw [stepOpt_false_false]
          simpa using congrArg (Option.map ((false, gx) :: ·)) (ih hp')
        | cons y pre' =>
          rcases y with ⟨sy, gy⟩
          cases sy with
          | false =>
            have hp' : countPeaks (((false, gy) :: pre') ++ [(false, a), (true, b)] ++ suf) ≤
                1 := by
              simpa [List.append_assoc] using hp
            change stepOpt ((false, gx) :: (false, gy) :: (pre' ++ [(false, a), (true, b)] ++
                suf)) =
              some ((false, gx) :: (((false, gy) :: pre') ++ u.map (true, ·) ++
                v.reverse.map (false, ·) ++ suf))
            rw [stepOpt_false_false]
            have ih' := ih hp'
            simpa [List.append_assoc] using congrArg (Option.map ((false, gx) :: ·)) ih'
          | true =>
            exfalso
            have hp' : 1 + countPeaks (((true, gy) :: pre') ++ [(false, a), (true, b)] ++ suf) ≤
                1 := by
              simpa [List.append_assoc] using hp
            have hge := countPeaks_pos_of_peak ((true, gy) :: pre') suf a b
            omega

private lemma countPeaks_inv (u : List (Gen 3)) :
    countPeaks (u.map (false, ·)) = 0 := by
  induction u with
  | nil => rfl
  | cons a u ih => cases u <;> [rfl; exact ih]

private lemma countPeaks_pos_inv (q₁ q₂ : List (Gen 3)) :
    countPeaks (q₁.map (true, ·) ++ q₂.reverse.map (false, ·)) = 0 := by
  induction q₁ with
  | nil => exact countPeaks_inv q₂.reverse
  | cons _ _ ih => exact ih

private lemma map_true_append_map_false_inj_aux {q₁ u₂ r₁ s₂ : List (Gen 3)}
    (h : q₁.map (true, ·) ++ u₂.map (false, ·) = r₁.map (true, ·) ++ s₂.map (false, ·)) :
    q₁ = r₁ ∧ u₂ = s₂ := by
  induction q₁ generalizing r₁ with
  | nil =>
    cases r₁ with
    | nil =>
      simp only [List.map_nil, List.nil_append] at h
      refine ⟨rfl, List.map_injective_iff.mpr (fun _ _ h' ↦ ?_) h⟩
      injection h'
    | cons _ _ => cases u₂ <;> simp at h
  | cons a q₁' ih =>
    cases r₁ with
    | nil => cases s₂ <;> simp at h
    | cons b r₁' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Prod.mk.injEq, true_and] at h
      rcases ih h.2 with ⟨hq, hr⟩
      exact ⟨congrArg₂ List.cons h.1 hq, hr⟩

private lemma map_true_append_map_false_inj {q₁ q₂ r₁ r₂ : List (Gen 3)}
    (h : q₁.map (true, ·) ++ q₂.reverse.map (false, ·) =
      r₁.map (true, ·) ++ r₂.reverse.map (false, ·)) :
    q₁ = r₁ ∧ q₂ = r₂ := by
  rcases map_true_append_map_false_inj_aux h with ⟨h1, h2⟩
  exact ⟨h1, List.reverse_injective h2⟩

private lemma reverses_stuck_two {uka ukb q₁ q₂ : List (Gen 3)}
    {w₁ w₂ : List (Bool × Gen 3)}
    (hw0_pk : countPeaks (uka.reverse.map (false, ·) ++ ukb.map (true, ·)) = 1)
    (hw1 : stepOpt (uka.reverse.map (false, ·) ++ ukb.map (true, ·)) = some w₁)
    (hw1_pk : countPeaks w₁ = 1)
    (hw2 : stepOpt w₁ = some w₂)
    (hw2_pk : countPeaks w₂ = 1)
    (hw3 : stepOpt w₂ = none)
    (hrev : sb3CompPres.Reverses uka ukb q₁ q₂) : False := by
  have htarget_pk := countPeaks_pos_inv q₁ q₂
  rcases Relation.ReflTransGen.cases_head hrev with h0 | ⟨y₁, hs₁, hr₁⟩
  · rw [← h0, hw0_pk] at htarget_pk; exact Nat.one_ne_zero htarget_pk
  · have hy1 : y₁ = w₁ := Option.some.inj
      ((stepOpt_eq_of_revStep hs₁ (le_of_eq hw0_pk)).symm.trans hw1)
    subst hy1
    rcases Relation.ReflTransGen.cases_head hr₁ with h1 | ⟨y₂, hs₂, hr₂⟩
    · rw [← h1, hw1_pk] at htarget_pk; exact Nat.one_ne_zero htarget_pk
    · have hy2 : y₂ = w₂ := Option.some.inj
        ((stepOpt_eq_of_revStep hs₂ (le_of_eq hw1_pk)).symm.trans hw2)
      subst hy2
      rcases Relation.ReflTransGen.cases_head hr₂ with h2 | ⟨y₃, hs₃, _⟩
      · rw [← h2, hw2_pk] at htarget_pk; exact Nat.one_ne_zero htarget_pk
      · have hy3 := stepOpt_eq_of_revStep hs₃ (le_of_eq hw2_pk)
        rw [hw3] at hy3; cases hy3

private lemma reverses_det_two {uka ukb q₁ q₂ r₁ r₂ : List (Gen 3)}
    {w₁ : List (Bool × Gen 3)}
    (hw0_pk : countPeaks (uka.reverse.map (false, ·) ++ ukb.map (true, ·)) = 1)
    (hw1 : stepOpt (uka.reverse.map (false, ·) ++ ukb.map (true, ·)) = some w₁)
    (hw1_pk : countPeaks w₁ = 1)
    (hw2 : stepOpt w₁ = some (r₁.map (true, ·) ++ r₂.reverse.map (false, ·)))
    (hrev : sb3CompPres.Reverses uka ukb q₁ q₂) :
    q₁ = r₁ ∧ q₂ = r₂ := by
  have htarget_pk := countPeaks_pos_inv q₁ q₂
  rcases Relation.ReflTransGen.cases_head hrev with h0 | ⟨y₁, hs₁, hr₁⟩
  · rw [← h0, hw0_pk] at htarget_pk; exact (Nat.one_ne_zero htarget_pk).elim
  · have hy1 : y₁ = w₁ := Option.some.inj
      ((stepOpt_eq_of_revStep hs₁ (le_of_eq hw0_pk)).symm.trans hw1)
    subst hy1
    rcases Relation.ReflTransGen.cases_head hr₁ with h1 | ⟨y₂, hs₂, hr₂⟩
    · rw [← h1, hw1_pk] at htarget_pk; exact (Nat.one_ne_zero htarget_pk).elim
    · have hy2 : y₂ = r₁.map (true, ·) ++ r₂.reverse.map (false, ·) := Option.some.inj
        ((stepOpt_eq_of_revStep hs₂ (le_of_eq hw1_pk)).symm.trans hw2)
      subst hy2
      rcases Relation.ReflTransGen.cases_head hr₂ with h2 | ⟨y₃, hs₃, _⟩
      · exact map_true_append_map_false_inj h2.symm
      · exact (not_revStep_of_countPeaks_zero (countPeaks_pos_inv r₁ r₂) hs₃).elim

private lemma sb3CompEquiv_gen (g : Gen 3) : sb3CompEquiv (sb3CompPres.gen g) = ofGen g := rfl

private lemma sb3CompEquiv_ofWord (w : List (Gen 3)) :
    sb3CompEquiv (sb3CompPres.ofWord w) = ofWord w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [Complemented.ComplementPresentation.ofWord_cons, map_mul, sb3CompEquiv_gen, ih,
      ofWord_cons]

private lemma ofWord_eq_of_pos {w₁ w₂ : List (Gen 3)}
    (h : ofWord w₁ = ofWord w₂) : sb3CompPres.ofWord w₁ = sb3CompPres.ofWord w₂ :=
  sb3CompEquiv.injective (by rw [sb3CompEquiv_ofWord, sb3CompEquiv_ofWord, h])

private lemma cube_valid_witness {a b : Gen 3}
    {uak uka ukb ubk q₁ q₂ r₁ r₂ uab uba q₃ : List (Gen 3)} {w₁ : List (Bool × Gen 3)}
    (hw0_pk : countPeaks (uka.reverse.map (false, ·) ++ ukb.map (true, ·)) = 1)
    (hw1 : stepOpt (uka.reverse.map (false, ·) ++ ukb.map (true, ·)) = some w₁)
    (hw1_pk : countPeaks w₁ = 1)
    (hw2 : stepOpt w₁ = some (r₁.map (true, ·) ++ r₂.reverse.map (false, ·)))
    (huab : sb3CompPres.comp a b = some uab)
    (huba : sb3CompPres.comp b a = some uba)
    (heq1 : ofWord (uak ++ r₁) = ofWord (uab ++ q₃))
    (heq2 : ofWord (ubk ++ r₂) = ofWord (uba ++ q₃))
    (hrev : sb3CompPres.Reverses uka ukb q₁ q₂) :
    ∃ uab' uba' : List (Gen 3), ∃ q₃' : sb3CompPres.Presented,
      sb3CompPres.comp a b = some uab' ∧ sb3CompPres.comp b a = some uba' ∧
      sb3CompPres.ofWord uak * sb3CompPres.ofWord q₁ = sb3CompPres.ofWord uab' * q₃' ∧
      sb3CompPres.ofWord ubk * sb3CompPres.ofWord q₂ = sb3CompPres.ofWord uba' * q₃' := by
  rcases reverses_det_two hw0_pk hw1 hw1_pk hw2 hrev with ⟨rfl, rfl⟩
  refine ⟨uab, uba, sb3CompPres.ofWord q₃, huab, huba, ?_, ?_⟩
  · simpa [Complemented.ComplementPresentation.ofWord_append] using ofWord_eq_of_pos heq1
  · simpa [Complemented.ComplementPresentation.ofWord_append] using ofWord_eq_of_pos heq2

private theorem sb3CompPres_cubeCondition : sb3CompPres.SatisfiesCubeCondition := by
  intro a k b uak uka ukb ubk q₁ q₂ hab hak hbk huak huka hukb hubk hrev
  rcases a with ia | ia <;> rcases k with ik | ik <;> rcases b with ib | ib <;>
    fin_cases ia <;> fin_cases ik <;> fin_cases ib
  all_goals
    first
    | exact (hab rfl).elim
    | exact (hak rfl).elim
    | exact (hbk rfl).elim
    | (cases huak; done)
    | (cases hukb; done)
    | (cases huak; cases huka; cases hukb; cases hubk)
  · exact cube_valid_witness (r₁ := [.sing 1]) (r₂ := [.sigma 1]) (uab := [.sing 0])
      (uba := [.sigma 0]) (q₃ := [.sigma 1, .sigma 0]) rfl rfl rfl rfl rfl rfl
      (by simpa [← mul_assoc] using sb3_mixed10) (by simpa [← mul_assoc] using sb3_sigma010.symm)
      hrev
  · exact cube_valid_witness (r₁ := [.sing 0]) (r₂ := [.sigma 0, .sigma 1])
      (uab := [.sigma 1, .sing 0]) (uba := [.sigma 0, .sigma 1]) (q₃ := [.sigma 0])
      rfl rfl rfl rfl rfl rfl (by simp [sb3_comm0])
      (by simpa [← mul_assoc] using sb3_sigma010.symm) hrev
  · exact cube_valid_witness (r₁ := [.sing 1]) (r₂ := [.sigma 1, .sigma 0])
      (uab := [.sigma 0, .sing 1]) (uba := [.sigma 1, .sigma 0]) (q₃ := [.sigma 1])
      rfl rfl rfl rfl rfl rfl (by simp [sb3_comm1])
      (by simpa [← mul_assoc] using sb3_sigma010) hrev
  · exact cube_valid_witness (r₁ := [.sing 0]) (r₂ := [.sigma 0]) (uab := [.sing 1])
      (uba := [.sigma 1]) (q₃ := [.sigma 0, .sigma 1]) rfl rfl rfl rfl rfl rfl
      (by simpa [← mul_assoc] using sb3_mixed01) (by simpa [← mul_assoc] using sb3_sigma010) hrev
  · exact cube_valid_witness (r₁ := [.sigma 1, .sigma 0]) (r₂ := [.sigma 1])
      (uab := [.sigma 1, .sigma 0]) (uba := [.sigma 0, .sigma 1]) (q₃ := [.sing 1])
      rfl rfl rfl rfl rfl rfl (by simpa [← mul_assoc] using sb3_mixed10.symm)
      (by simp [sb3_comm1]) hrev
  · exact cube_valid_witness (r₁ := [.sigma 0]) (r₂ := [.sigma 0, .sigma 1])
      (uab := [.sigma 1, .sigma 0]) (uba := [.sigma 0, .sigma 1]) (q₃ := [.sing 0])
      rfl rfl rfl rfl rfl rfl (by simp [sb3_comm0])
      (by simpa [← mul_assoc] using sb3_mixed01.symm) hrev
  · exact cube_valid_witness (r₁ := [.sigma 1]) (r₂ := [.sigma 1, .sigma 0])
      (uab := [.sigma 0, .sigma 1]) (uba := [.sigma 1, .sigma 0]) (q₃ := [.sing 1])
      rfl rfl rfl rfl rfl rfl (by simp [sb3_comm1])
      (by simpa [← mul_assoc] using sb3_mixed10.symm) hrev
  · exact cube_valid_witness (r₁ := [.sigma 0, .sigma 1]) (r₂ := [.sigma 0])
      (uab := [.sigma 0, .sigma 1]) (uba := [.sigma 1, .sigma 0]) (q₃ := [.sing 0])
      rfl rfl rfl rfl rfl rfl (by simpa [← mul_assoc] using sb3_mixed01.symm)
      (by simp [sb3_comm0]) hrev
  · exact cube_valid_witness (r₁ := [.sigma 1, .sigma 0]) (r₂ := [.sing 1])
      (uab := [.sigma 1, .sigma 0]) (uba := [.sigma 0, .sing 1]) (q₃ := [.sigma 1])
      rfl rfl rfl rfl rfl rfl (by simpa [← mul_assoc] using sb3_sigma010)
      (by simp [sb3_comm1]) hrev
  · exact cube_valid_witness (r₁ := [.sigma 1]) (r₂ := [.sing 1]) (uab := [.sigma 0])
      (uba := [.sing 0]) (q₃ := [.sigma 1, .sigma 0]) rfl rfl rfl rfl rfl rfl
      (by simpa [← mul_assoc] using sb3_sigma010.symm) (by simpa [← mul_assoc] using sb3_mixed10)
      hrev
  · exact cube_valid_witness (r₁ := [.sigma 0]) (r₂ := [.sing 0]) (uab := [.sigma 1])
      (uba := [.sing 1]) (q₃ := [.sigma 0, .sigma 1]) rfl rfl rfl rfl rfl rfl
      (by simpa [← mul_assoc] using sb3_sigma010) (by simpa [← mul_assoc] using sb3_mixed01) hrev
  · exact cube_valid_witness (r₁ := [.sigma 0, .sigma 1]) (r₂ := [.sing 0])
      (uab := [.sigma 0, .sigma 1]) (uba := [.sigma 1, .sing 0]) (q₃ := [.sigma 0])
      rfl rfl rfl rfl rfl rfl (by simpa [← mul_assoc] using sb3_sigma010.symm)
      (by simp [sb3_comm0]) hrev
  all_goals exact (reverses_stuck_two rfl rfl rfl rfl rfl rfl hrev).elim

private lemma ofGen_mul_eq_ofGen_mul_iff (a b : Gen 3)
    (u v : PositiveSingularBraidMonoid 3) :
    ofGen a * u = ofGen b * v ↔
      ∃ uab uba : List (Gen 3), ∃ w : PositiveSingularBraidMonoid 3,
        sb3Comp a b = some uab ∧ sb3Comp b a = some uba ∧
        u = ofWord uab * w ∧ v = ofWord uba * w := by
  constructor
  · intro h
    have hc : sb3CompPres.gen a * sb3CompEquiv.symm u =
        sb3CompPres.gen b * sb3CompEquiv.symm v := by
      apply sb3CompEquiv.injective
      simpa [map_mul, sb3CompEquiv_gen] using h
    rcases (sb3CompPres.gen_mul_eq_gen_mul_iff sb3CompPres_cubeCondition a b _ _).mp hc with
      ⟨uab, uba, w, huab, huba, hu, hv⟩
    refine ⟨uab, uba, sb3CompEquiv w, huab, huba, ?_, ?_⟩
    · simpa [map_mul, sb3CompEquiv_ofWord] using congrArg sb3CompEquiv hu
    · simpa [map_mul, sb3CompEquiv_ofWord] using congrArg sb3CompEquiv hv
  · rintro ⟨uab, uba, w, huab, huba, rfl, rfl⟩
    have hpos := congrArg sb3CompEquiv (sb3CompPres.gen_mul_ofWord_comp huab huba)
    simp only [map_mul, sb3CompEquiv_gen, sb3CompEquiv_ofWord] at hpos
    rw [← mul_assoc, ← mul_assoc]
    exact congrArg (· * w) hpos

private lemma mul_ofGen_eq_mul_ofGen_iff (a b : Gen 3)
    (u v : PositiveSingularBraidMonoid 3) :
    u * ofGen a = v * ofGen b ↔
      ∃ uab uba : List (Gen 3), ∃ z : PositiveSingularBraidMonoid 3,
        sb3Comp a b = some uab ∧ sb3Comp b a = some uba ∧
        u = z * ofWord uab.reverse ∧ v = z * ofWord uba.reverse := by
  constructor
  · intro h
    have hrev := congrArg (reverseSymm (n := 3)) h
    rw [reverseSymm_mul, reverseSymm_mul, reverseSymm_ofGen, reverseSymm_ofGen] at hrev
    rcases (ofGen_mul_eq_ofGen_mul_iff a b _ _).mp hrev with
      ⟨uab, uba, w, huab, huba, hu, hv⟩
    refine ⟨uab, uba, reverseSymm w, huab, huba, ?_, ?_⟩
    · have hu' := congrArg (reverseSymm (n := 3)) hu
      rwa [reverseSymm_reverseSymm, reverseSymm_mul, reverseSymm_ofWord] at hu'
    · have hv' := congrArg (reverseSymm (n := 3)) hv
      rwa [reverseSymm_reverseSymm, reverseSymm_mul, reverseSymm_ofWord] at hv'
  · rintro ⟨uab, uba, z, huab, huba, rfl, rfl⟩
    apply reverseSymm_injective 3
    simp only [reverseSymm_mul, reverseSymm_ofGen, reverseSymm_ofWord, List.reverse_reverse]
    exact (ofGen_mul_eq_ofGen_mul_iff a b _ _).mpr ⟨uab, uba, reverseSymm z, huab, huba, rfl, rfl⟩

private lemma mul_left_cancel_three {x y z : PositiveSingularBraidMonoid 3}
    (h : x * y = x * z) : y = z := by
  have _ := sb3CompPres.isLeftCancelMul sb3CompPres_cubeCondition
  apply sb3CompEquiv.symm.injective
  have h' : sb3CompEquiv.symm x * sb3CompEquiv.symm y =
      sb3CompEquiv.symm x * sb3CompEquiv.symm z := by
    simpa [map_mul] using congrArg sb3CompEquiv.symm h
  exact mul_left_cancel h'

private lemma mul_right_cancel_three {x y z : PositiveSingularBraidMonoid 3}
    (h : y * x = z * x) : y = z := by
  apply reverseSymm_injective 3
  have hr : reverseSymm x * reverseSymm y = reverseSymm x * reverseSymm z := by
    simpa [reverseSymm_mul] using congrArg (reverseSymm (n := 3)) h
  exact mul_left_cancel_three hr

private lemma mul_sing0_ne_mul_sing1 (u v : PositiveSingularBraidMonoid 3) :
    u * sing 0 ≠ v * sing 1 := by
  intro h
  rcases (mul_ofGen_eq_mul_ofGen_iff (.sing 0) (.sing 1) u v).mp h with ⟨_, _, _, hc, _, _, _⟩
  cases hc

private lemma mul_sigma0_eq_mul_sigma1_iff (u v : PositiveSingularBraidMonoid 3) :
    u * sigma 0 = v * sigma 1 ↔
      ∃ z : PositiveSingularBraidMonoid 3, u = z * (sigma 0 * sigma 1) ∧
        v = z * (sigma 1 * sigma 0) := by
  rw [← ofGen_sigma, ← ofGen_sigma, mul_ofGen_eq_mul_ofGen_iff]
  constructor
  · rintro ⟨_, _, z, h1, h2, rfl, rfl⟩; cases h1; cases h2; exact ⟨z, by simp, by simp⟩
  · rintro ⟨z, rfl, rfl⟩; exact ⟨[.sigma 1, .sigma 0], [.sigma 0, .sigma 1], z, rfl, rfl,
      by simp, by simp⟩

private lemma mul_sing0_eq_mul_sigma0_iff (u v : PositiveSingularBraidMonoid 3) :
    u * sing 0 = v * sigma 0 ↔
      ∃ z : PositiveSingularBraidMonoid 3, u = z * sigma 0 ∧ v = z * sing 0 := by
  rw [← ofGen_sing, ← ofGen_sigma, mul_ofGen_eq_mul_ofGen_iff]
  constructor
  · rintro ⟨_, _, z, h1, h2, rfl, rfl⟩; cases h1; cases h2; exact ⟨z, by simp, by simp⟩
  · rintro ⟨z, rfl, rfl⟩; exact ⟨[.sigma 0], [.sing 0], z, rfl, rfl, by simp, by simp⟩

private lemma mul_sing1_eq_mul_sigma1_iff (u v : PositiveSingularBraidMonoid 3) :
    u * sing 1 = v * sigma 1 ↔
      ∃ z : PositiveSingularBraidMonoid 3, u = z * sigma 1 ∧ v = z * sing 1 := by
  rw [← ofGen_sing, ← ofGen_sigma, mul_ofGen_eq_mul_ofGen_iff]
  constructor
  · rintro ⟨_, _, z, h1, h2, rfl, rfl⟩; cases h1; cases h2; exact ⟨z, by simp, by simp⟩
  · rintro ⟨z, rfl, rfl⟩; exact ⟨[.sigma 1], [.sing 1], z, rfl, rfl, by simp, by simp⟩

private lemma mul_sing0_eq_mul_sigma1_iff (u v : PositiveSingularBraidMonoid 3) :
    u * sing 0 = v * sigma 1 ↔
      ∃ z : PositiveSingularBraidMonoid 3, u = z * (sigma 0 * sigma 1) ∧
        v = z * (sing 1 * sigma 0) := by
  rw [← ofGen_sing, ← ofGen_sigma, mul_ofGen_eq_mul_ofGen_iff]
  constructor
  · rintro ⟨_, _, z, h1, h2, rfl, rfl⟩; cases h1; cases h2; exact ⟨z, by simp, by simp⟩
  · rintro ⟨z, rfl, rfl⟩; exact ⟨[.sigma 1, .sigma 0], [.sigma 0, .sing 1], z, rfl, rfl,
      by simp, by simp⟩

private lemma mul_sing1_eq_mul_sigma0_iff (u v : PositiveSingularBraidMonoid 3) :
    u * sing 1 = v * sigma 0 ↔
      ∃ z : PositiveSingularBraidMonoid 3, u = z * (sigma 1 * sigma 0) ∧
        v = z * (sing 0 * sigma 1) := by
  rw [← ofGen_sing, ← ofGen_sigma, mul_ofGen_eq_mul_ofGen_iff]
  constructor
  · rintro ⟨_, _, z, h1, h2, rfl, rfl⟩; cases h1; cases h2; exact ⟨z, by simp, by simp⟩
  · rintro ⟨z, rfl, rfl⟩; exact ⟨[.sigma 0, .sigma 1], [.sigma 1, .sing 0], z, rfl, rfl,
      by simp, by simp⟩

private lemma exists_ofGen_rightDvd_of_ne_one {w : PositiveSingularBraidMonoid 3} (hw : w ≠ 1) :
    ∃ g : Gen 3, Monoid.RightDvd w (ofGen g) := by
  obtain ⟨l, rfl⟩ := ofWord_surjective 3 w
  rcases List.eq_nil_or_concat l with rfl | ⟨l', g, rfl⟩
  · exact (hw rfl).elim
  · exact ⟨g, ofWord l', by simp⟩

end PrivateComplementedSB3

/-! ### Greedy normal-form cells $M_3^1, \dots, M_3^8$ and Table 1 predecessors -/

/-- Index type for the $m = 3! + 2 = 8$ right-greedy normal-form cells $M_3^1, \dots, M_3^8$ of
the $3$-strand positive singular braid monoid $SB_3^+$. -/
inductive SB3Cell : Type
  | g1 | g2 | g3 | g4 | g5 | g6 | g7 | g8
  deriving DecidableEq, Inhabited

/-- Equivalence between `SB3Cell` and `Fin 8`. -/
def sb3CellEquivFin8 : SB3Cell ≃ Fin 8 where
  toFun
    | .g1 => 0 | .g2 => 1 | .g3 => 2 | .g4 => 3
    | .g5 => 4 | .g6 => 5 | .g7 => 6 | .g8 => 7
  invFun
    | 0 => .g1 | 1 => .g2 | 2 => .g3 | 3 => .g4
    | 4 => .g5 | 5 => .g6 | 6 => .g7 | 7 => .g8
  left_inv c := by cases c <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite enumeration instance for `SB3Cell`. -/
instance instFintypeSB3Cell : Fintype SB3Cell :=
  Fintype.ofEquiv (Fin 8) sb3CellEquivFin8.symm

@[simp, grind =]
theorem card_sb3Cell : Fintype.card SB3Cell = 8 :=
  Fintype.card_congr sb3CellEquivFin8

/-- The canonical right factor $g_i \in SB_3^+$ associated with each cell `c : SB3Cell`:
$g_1 = 1$, $g_2 = \sigma_1$, $g_3 = \sigma_2$, $g_4 = \sigma_1 \sigma_2$,
$g_5 = \sigma_2 \sigma_1$, $g_6 = \Delta_3 = \sigma_1 \sigma_2 \sigma_1$, $g_7 = x_1$, and
$g_8 = x_2$ (indexed $0, 1$ in Lean). -/
def sb3Factor : SB3Cell → PositiveSingularBraidMonoid 3
  | .g1 => 1 | .g2 => sigma 0 | .g3 => sigma 1 | .g4 => sigma 0 * sigma 1
  | .g5 => sigma 1 * sigma 0 | .g6 => sigma 0 * sigma 1 * sigma 0 | .g7 => sing 0 | .g8 => sing 1

/-- Value of `sb3Factor` on cell `.g1`. -/
theorem sb3Factor_g1 : sb3Factor .g1 = 1 := rfl
/-- Value of `sb3Factor` on cell `.g2`. -/
theorem sb3Factor_g2 : sb3Factor .g2 = sigma 0 := rfl
/-- Value of `sb3Factor` on cell `.g3`. -/
theorem sb3Factor_g3 : sb3Factor .g3 = sigma 1 := rfl
/-- Value of `sb3Factor` on cell `.g4`. -/
theorem sb3Factor_g4 : sb3Factor .g4 = sigma 0 * sigma 1 := rfl
/-- Value of `sb3Factor` on cell `.g5`. -/
theorem sb3Factor_g5 : sb3Factor .g5 = sigma 1 * sigma 0 := rfl
/-- Value of `sb3Factor` on cell `.g6`. -/
theorem sb3Factor_g6 : sb3Factor .g6 = sigma 0 * sigma 1 * sigma 0 := rfl
/-- Value of `sb3Factor` on cell `.g7`. -/
theorem sb3Factor_g7 : sb3Factor .g7 = sing 0 := rfl
/-- Value of `sb3Factor` on cell `.g8`. -/
theorem sb3Factor_g8 : sb3Factor .g8 = sing 1 := rfl

/-- The word length $l_i$ of the canonical right factor `sb3Factor c`. -/
def sb3FactorLen : SB3Cell → ℕ
  | .g1 => 0 | .g2 => 1 | .g3 => 1 | .g4 => 2
  | .g5 => 2 | .g6 => 3 | .g7 => 1 | .g8 => 1

/-- Value of `sb3FactorLen` on cell `.g1`. -/
theorem sb3FactorLen_g1 : sb3FactorLen .g1 = 0 := rfl
/-- Value of `sb3FactorLen` on cell `.g2`. -/
theorem sb3FactorLen_g2 : sb3FactorLen .g2 = 1 := rfl
/-- Value of `sb3FactorLen` on cell `.g3`. -/
theorem sb3FactorLen_g3 : sb3FactorLen .g3 = 1 := rfl
/-- Value of `sb3FactorLen` on cell `.g4`. -/
theorem sb3FactorLen_g4 : sb3FactorLen .g4 = 2 := rfl
/-- Value of `sb3FactorLen` on cell `.g5`. -/
theorem sb3FactorLen_g5 : sb3FactorLen .g5 = 2 := rfl
/-- Value of `sb3FactorLen` on cell `.g6`. -/
theorem sb3FactorLen_g6 : sb3FactorLen .g6 = 3 := rfl
/-- Value of `sb3FactorLen` on cell `.g7`. -/
theorem sb3FactorLen_g7 : sb3FactorLen .g7 = 1 := rfl
/-- Value of `sb3FactorLen` on cell `.g8`. -/
theorem sb3FactorLen_g8 : sb3FactorLen .g8 = 1 := rfl

/-- The word length of `sb3Factor c` in $SB_3^+$ equals `sb3FactorLen c`. -/
@[simp, grind =]
theorem wordLen_sb3Factor (c : SB3Cell) : wordLen (sb3Factor c) = sb3FactorLen c := by
  cases c <;> simp [sb3Factor, sb3FactorLen]

/-- Predecessor sets $\mathrm{Pred}(g_i) \subseteq \{g_2, \dots, g_8\}$ in the right-greedy normal
form for $SB_3^+$. -/
def sb3Pred : SB3Cell → Finset SB3Cell
  | .g1 => ∅ | .g2 => {.g2, .g5, .g7, .g8} | .g3 => {.g3, .g4, .g7, .g8}
  | .g4 => {.g2, .g5, .g7, .g8} | .g5 => {.g3, .g4, .g7, .g8}
  | .g6 => {.g2, .g3, .g4, .g5, .g6, .g7, .g8} | .g7 => {.g3, .g7, .g8} | .g8 => {.g2, .g7, .g8}

/-- Membership predicate for the $8$ right-greedy normal-form cells $M_3^1, \dots, M_3^8$ of
`PositiveSingularBraidMonoid 3`, characterized by maximal canonical right divisors. -/
def sb3MemCell (c : SB3Cell) (w : PositiveSingularBraidMonoid 3) : Prop :=
  match c with
  | .g1 => w = 1
  | .g2 =>
      Monoid.RightDvd w (sigma 0) ∧ ¬ Monoid.RightDvd w (sigma 1) ∧
        ¬ Monoid.RightDvd w (sb3Factor .g5)
  | .g3 =>
      Monoid.RightDvd w (sigma 1) ∧ ¬ Monoid.RightDvd w (sigma 0) ∧
        ¬ Monoid.RightDvd w (sb3Factor .g4)
  | .g4 => Monoid.RightDvd w (sb3Factor .g4) ∧ ¬ Monoid.RightDvd w (sb3Factor .g6)
  | .g5 => Monoid.RightDvd w (sb3Factor .g5) ∧ ¬ Monoid.RightDvd w (sb3Factor .g6)
  | .g6 => Monoid.RightDvd w (sb3Factor .g6)
  | .g7 =>
      Monoid.RightDvd w (sing 0) ∧ ¬ Monoid.RightDvd w (sigma 0) ∧
        ¬ Monoid.RightDvd w (sigma 1)
  | .g8 =>
      Monoid.RightDvd w (sing 1) ∧ ¬ Monoid.RightDvd w (sigma 0) ∧
        ¬ Monoid.RightDvd w (sigma 1)

/-- Cell `.g1` membership characterization. -/
theorem sb3MemCell_g1_iff (w : PositiveSingularBraidMonoid 3) :
    sb3MemCell .g1 w ↔ w = 1 := Iff.rfl

/-- Cell `.g2` membership characterization. -/
theorem sb3MemCell_g2_iff (w : PositiveSingularBraidMonoid 3) :
    sb3MemCell .g2 w ↔
      Monoid.RightDvd w (sigma 0) ∧ ¬ Monoid.RightDvd w (sigma 1) ∧
        ¬ Monoid.RightDvd w (sb3Factor .g5) := Iff.rfl

/-- Cell `.g3` membership characterization. -/
theorem sb3MemCell_g3_iff (w : PositiveSingularBraidMonoid 3) :
    sb3MemCell .g3 w ↔
      Monoid.RightDvd w (sigma 1) ∧ ¬ Monoid.RightDvd w (sigma 0) ∧
        ¬ Monoid.RightDvd w (sb3Factor .g4) := Iff.rfl

/-- Cell `.g4` membership characterization. -/
theorem sb3MemCell_g4_iff (w : PositiveSingularBraidMonoid 3) :
    sb3MemCell .g4 w ↔
      Monoid.RightDvd w (sb3Factor .g4) ∧ ¬ Monoid.RightDvd w (sb3Factor .g6) := Iff.rfl

/-- Cell `.g5` membership characterization. -/
theorem sb3MemCell_g5_iff (w : PositiveSingularBraidMonoid 3) :
    sb3MemCell .g5 w ↔
      Monoid.RightDvd w (sb3Factor .g5) ∧ ¬ Monoid.RightDvd w (sb3Factor .g6) := Iff.rfl

/-- Cell `.g6` membership characterization. -/
theorem sb3MemCell_g6_iff (w : PositiveSingularBraidMonoid 3) :
    sb3MemCell .g6 w ↔ Monoid.RightDvd w (sb3Factor .g6) := Iff.rfl

/-- Cell `.g7` membership characterization. -/
theorem sb3MemCell_g7_iff (w : PositiveSingularBraidMonoid 3) :
    sb3MemCell .g7 w ↔
      Monoid.RightDvd w (sing 0) ∧ ¬ Monoid.RightDvd w (sigma 0) ∧
        ¬ Monoid.RightDvd w (sigma 1) := Iff.rfl

/-- Cell `.g8` membership characterization. -/
theorem sb3MemCell_g8_iff (w : PositiveSingularBraidMonoid 3) :
    sb3MemCell .g8 w ↔
      Monoid.RightDvd w (sing 1) ∧ ¬ Monoid.RightDvd w (sigma 0) ∧
        ¬ Monoid.RightDvd w (sigma 1) := Iff.rfl

private lemma rightDvd_g6_iff (w : PositiveSingularBraidMonoid 3) :
    Monoid.RightDvd w (sb3Factor .g6) ↔
      Monoid.RightDvd w (sigma 0) ∧ Monoid.RightDvd w (sigma 1) := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨⟨z * sigma 0 * sigma 1, by simp [sb3Factor, mul_assoc]⟩, ?_⟩
    exact ⟨z * sigma 1 * sigma 0, by rw [sb3Factor, sb3_sigma010]; simp [mul_assoc]⟩
  · rintro ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
    rcases (mul_sigma0_eq_mul_sigma1_iff u v).mp hv with ⟨z, rfl, _⟩
    exact ⟨z, by simp [sb3Factor, mul_assoc]⟩

private lemma rightDvd_sigma1_of_g4 {w : PositiveSingularBraidMonoid 3}
    (h : Monoid.RightDvd w (sb3Factor .g4)) : Monoid.RightDvd w (sigma 1) := by
  rcases h with ⟨z, rfl⟩
  exact ⟨z * sigma 0, by simp [sb3Factor, mul_assoc]⟩

private lemma rightDvd_sigma0_of_g5 {w : PositiveSingularBraidMonoid 3}
    (h : Monoid.RightDvd w (sb3Factor .g5)) : Monoid.RightDvd w (sigma 0) := by
  rcases h with ⟨z, rfl⟩
  exact ⟨z * sigma 1, by simp [sb3Factor, mul_assoc]⟩

private lemma ne_one_of_rightDvd_factor {c : SB3Cell} (hc : c ≠ .g1)
    {w : PositiveSingularBraidMonoid 3} (h : Monoid.RightDvd w (sb3Factor c)) : w ≠ 1 := by
  rintro rfl
  rcases h with ⟨z, hz⟩
  have hlen := congrArg wordLen hz
  cases c <;> simp [sb3FactorLen] at hc hlen

private lemma sb3MemCell_ne_one {c : SB3Cell} {w : PositiveSingularBraidMonoid 3}
    (hc : c ≠ .g1) (hw : sb3MemCell c w) : w ≠ 1 := by
  cases c with
  | g1 => exact (hc rfl).elim
  | g2 => exact ne_one_of_rightDvd_factor (c := .g2) (by decide) hw.1
  | g3 => exact ne_one_of_rightDvd_factor (c := .g3) (by decide) hw.1
  | g4 => exact ne_one_of_rightDvd_factor (c := .g4) (by decide) hw.1
  | g5 => exact ne_one_of_rightDvd_factor (c := .g5) (by decide) hw.1
  | g6 => exact ne_one_of_rightDvd_factor (c := .g6) (by decide) hw
  | g7 => exact ne_one_of_rightDvd_factor (c := .g7) (by decide) hw.1
  | g8 => exact ne_one_of_rightDvd_factor (c := .g8) (by decide) hw.1

private noncomputable def sb3Classify (w : PositiveSingularBraidMonoid 3) : SB3Cell := by
  classical
  exact if w = 1 then .g1
    else if Monoid.RightDvd w (sigma 0) then
      if Monoid.RightDvd w (sigma 1) then .g6
      else if Monoid.RightDvd w (sb3Factor .g5) then .g5 else .g2
    else if Monoid.RightDvd w (sigma 1) then
      if Monoid.RightDvd w (sb3Factor .g4) then .g4 else .g3
    else if Monoid.RightDvd w (sing 0) then .g7 else .g8

private lemma sb3Classify_eq_of_memCell {c : SB3Cell} {w : PositiveSingularBraidMonoid 3}
    (h : sb3MemCell c w) : sb3Classify w = c := by
  classical
  have hg6 := rightDvd_g6_iff w
  cases c with
  | g1 =>
    have hw : w = 1 := h
    simp only [sb3Classify, hw, ↓reduceIte]
  | g2 => simp only [sb3Classify, sb3MemCell_ne_one (by decide) h, h.1, h.2.1, h.2.2, ↓reduceIte]
  | g3 => simp only [sb3Classify, sb3MemCell_ne_one (by decide) h, h.1, h.2.1, h.2.2, ↓reduceIte]
  | g4 =>
    have h1 := rightDvd_sigma1_of_g4 h.1
    have hn0 : ¬ Monoid.RightDvd w (sigma 0) := fun h0 ↦ h.2 (hg6.mpr ⟨h0, h1⟩)
    simp only [sb3Classify, sb3MemCell_ne_one (by decide) h, hn0, h1, h.1, ↓reduceIte]
  | g5 =>
    have h0 := rightDvd_sigma0_of_g5 h.1
    have hn1 : ¬ Monoid.RightDvd w (sigma 1) := fun h1 ↦ h.2 (hg6.mpr ⟨h0, h1⟩)
    simp only [sb3Classify, sb3MemCell_ne_one (by decide) h, h0, hn1, h.1, ↓reduceIte]
  | g6 =>
    simp only [sb3Classify, sb3MemCell_ne_one (by decide) h, (hg6.mp h).1, (hg6.mp h).2,
      ↓reduceIte]
  | g7 => simp only [sb3Classify, sb3MemCell_ne_one (by decide) h, h.1, h.2.1, h.2.2, ↓reduceIte]
  | g8 =>
    have hn_s0 : ¬ Monoid.RightDvd w (sing 0) := by
      rintro ⟨u, rfl⟩; rcases h.1 with ⟨v, hv⟩; exact mul_sing0_ne_mul_sing1 u v hv
    simp only [sb3Classify, sb3MemCell_ne_one (by decide) h, hn_s0, h.2.1, h.2.2, ↓reduceIte]

/-- The $8$ cells `sb3MemCell c` are pairwise disjoint on `PositiveSingularBraidMonoid 3`. -/
theorem sb3MemCell_disjoint {c₁ c₂ : SB3Cell} {w : PositiveSingularBraidMonoid 3}
    (h₁ : sb3MemCell c₁ w) (h₂ : sb3MemCell c₂ w) : c₁ = c₂ :=
  (sb3Classify_eq_of_memCell h₁).symm.trans (sb3Classify_eq_of_memCell h₂)

/-- Every element of `PositiveSingularBraidMonoid 3` belongs to a unique cell `c : SB3Cell`. -/
theorem existsUnique_sb3MemCell (w : PositiveSingularBraidMonoid 3) :
    ∃! c : SB3Cell, sb3MemCell c w := by
  suffices hex : ∃ c : SB3Cell, sb3MemCell c w by
    rcases hex with ⟨c, hc⟩
    exact ⟨c, hc, fun c' hc' ↦ sb3MemCell_disjoint hc' hc⟩
  by_cases hw : w = 1
  · exact ⟨.g1, hw⟩
  by_cases hσ0 : Monoid.RightDvd w (sigma 0)
  · by_cases hσ1 : Monoid.RightDvd w (sigma 1)
    · exact ⟨.g6, (rightDvd_g6_iff w).mpr ⟨hσ0, hσ1⟩⟩
    · by_cases hg5 : Monoid.RightDvd w (sb3Factor .g5)
      · exact ⟨.g5, hg5, fun hg6 ↦ hσ1 ((rightDvd_g6_iff w).mp hg6).2⟩
      · exact ⟨.g2, hσ0, hσ1, hg5⟩
  · by_cases hσ1 : Monoid.RightDvd w (sigma 1)
    · by_cases hg4 : Monoid.RightDvd w (sb3Factor .g4)
      · exact ⟨.g4, hg4, fun hg6 ↦ hσ0 ((rightDvd_g6_iff w).mp hg6).1⟩
      · exact ⟨.g3, hσ1, hσ0, hg4⟩
    · rcases exists_ofGen_rightDvd_of_ne_one hw with ⟨g, hg⟩
      rcases g with i | i <;> fin_cases i
      · exact (hσ0 hg).elim
      · exact (hσ1 hg).elim
      · exact ⟨.g7, hg, hσ0, hσ1⟩
      · exact ⟨.g8, hg, hσ0, hσ1⟩

/-- The unique cell index `c : SB3Cell` containing `w : PositiveSingularBraidMonoid 3`. -/
noncomputable def sb3CellOf (w : PositiveSingularBraidMonoid 3) : SB3Cell :=
  (existsUnique_sb3MemCell w).choose

/-- Every element belongs to its assigned cell `sb3CellOf w`. -/
theorem sb3MemCell_sb3CellOf (w : PositiveSingularBraidMonoid 3) :
    sb3MemCell (sb3CellOf w) w :=
  (existsUnique_sb3MemCell w).choose_spec.1

/-- `sb3CellOf w = c` holds if and only if `sb3MemCell c w`. -/
@[simp]
theorem sb3CellOf_eq_iff {w : PositiveSingularBraidMonoid 3} {c : SB3Cell} :
    sb3CellOf w = c ↔ sb3MemCell c w :=
  ⟨fun h ↦ h ▸ sb3MemCell_sb3CellOf w,
    fun hc ↦ ((existsUnique_sb3MemCell w).choose_spec.2 c hc).symm⟩

private lemma pred_g2_iff (u : PositiveSingularBraidMonoid 3) :
    (sb3MemCell .g1 u ∨ ∃ j ∈ sb3Pred .g2, sb3MemCell j u) ↔ ¬ Monoid.RightDvd u (sigma 1) := by
  constructor
  · rintro (rfl | ⟨j, hj, hju⟩)
    · exact fun h ↦ ne_one_of_rightDvd_factor (c := .g3) (by decide) h rfl
    · fin_cases hj <;> [exact hju.2.1;
        exact fun h1 ↦ hju.2 ((rightDvd_g6_iff u).mpr ⟨rightDvd_sigma0_of_g5 hju.1, h1⟩);
        exact hju.2.2; exact hju.2.2]
  · intro hn1; have hcell := sb3MemCell_sb3CellOf u
    cases hc : sb3CellOf u <;> rw [hc] at hcell <;>
      try first | exact Or.inl hcell | exact Or.inr ⟨_, by decide, hcell⟩
    exacts [(hn1 hcell.1).elim, (hn1 (rightDvd_sigma1_of_g4 hcell.1)).elim,
      (hn1 ((rightDvd_g6_iff u).mp hcell).2).elim]

private lemma pred_g3_iff (u : PositiveSingularBraidMonoid 3) :
    (sb3MemCell .g1 u ∨ ∃ j ∈ sb3Pred .g3, sb3MemCell j u) ↔ ¬ Monoid.RightDvd u (sigma 0) := by
  constructor
  · rintro (rfl | ⟨j, hj, hju⟩)
    · exact fun h ↦ ne_one_of_rightDvd_factor (c := .g2) (by decide) h rfl
    · fin_cases hj <;> [exact hju.2.1;
        exact fun h0 ↦ hju.2 ((rightDvd_g6_iff u).mpr ⟨h0, rightDvd_sigma1_of_g4 hju.1⟩);
        exact hju.2.1; exact hju.2.1]
  · intro hn0; have hcell := sb3MemCell_sb3CellOf u
    cases hc : sb3CellOf u <;> rw [hc] at hcell <;>
      try first | exact Or.inl hcell | exact Or.inr ⟨_, by decide, hcell⟩
    exacts [(hn0 hcell.1).elim, (hn0 (rightDvd_sigma0_of_g5 hcell.1)).elim,
      (hn0 ((rightDvd_g6_iff u).mp hcell).1).elim]

private lemma pred_g7_iff (u : PositiveSingularBraidMonoid 3) :
    (sb3MemCell .g1 u ∨ ∃ j ∈ sb3Pred .g7, sb3MemCell j u) ↔
      ¬ Monoid.RightDvd u (sigma 0) ∧ ¬ Monoid.RightDvd u (sb3Factor .g4) := by
  constructor
  · rintro (rfl | ⟨j, hj, hju⟩)
    · exact ⟨fun h ↦ ne_one_of_rightDvd_factor (c := .g2) (by decide) h rfl,
        fun h ↦ ne_one_of_rightDvd_factor (c := .g4) (by decide) h rfl⟩
    · fin_cases hj <;> [exact ⟨hju.2.1, hju.2.2⟩;
        exact ⟨hju.2.1, fun h4 ↦ hju.2.2 (rightDvd_sigma1_of_g4 h4)⟩;
        exact ⟨hju.2.1, fun h4 ↦ hju.2.2 (rightDvd_sigma1_of_g4 h4)⟩]
  · rintro ⟨hn0, hn4⟩; have hcell := sb3MemCell_sb3CellOf u
    cases hc : sb3CellOf u <;> rw [hc] at hcell <;>
      try first | exact Or.inl hcell | exact Or.inr ⟨_, by decide, hcell⟩
    exacts [(hn0 hcell.1).elim, (hn4 hcell.1).elim,
      (hn0 (rightDvd_sigma0_of_g5 hcell.1)).elim, (hn0 ((rightDvd_g6_iff u).mp hcell).1).elim]

private lemma pred_g8_iff (u : PositiveSingularBraidMonoid 3) :
    (sb3MemCell .g1 u ∨ ∃ j ∈ sb3Pred .g8, sb3MemCell j u) ↔
      ¬ Monoid.RightDvd u (sigma 1) ∧ ¬ Monoid.RightDvd u (sb3Factor .g5) := by
  constructor
  · rintro (rfl | ⟨j, hj, hju⟩)
    · exact ⟨fun h ↦ ne_one_of_rightDvd_factor (c := .g3) (by decide) h rfl,
        fun h ↦ ne_one_of_rightDvd_factor (c := .g5) (by decide) h rfl⟩
    · fin_cases hj <;> [exact ⟨hju.2.1, hju.2.2⟩;
        exact ⟨hju.2.2, fun h5 ↦ hju.2.1 (rightDvd_sigma0_of_g5 h5)⟩;
        exact ⟨hju.2.2, fun h5 ↦ hju.2.1 (rightDvd_sigma0_of_g5 h5)⟩]
  · rintro ⟨hn1, hn5⟩; have hcell := sb3MemCell_sb3CellOf u
    cases hc : sb3CellOf u <;> rw [hc] at hcell <;>
      try first | exact Or.inl hcell | exact Or.inr ⟨_, by decide, hcell⟩
    exacts [(hn1 hcell.1).elim, (hn1 (rightDvd_sigma1_of_g4 hcell.1)).elim,
      (hn5 hcell.1).elim, (hn1 ((rightDvd_g6_iff u).mp hcell).2).elim]

private lemma pred_g6_true (u : PositiveSingularBraidMonoid 3) :
    sb3MemCell .g1 u ∨ ∃ j ∈ sb3Pred .g6, sb3MemCell j u := by
  have hcell := sb3MemCell_sb3CellOf u
  cases hc : sb3CellOf u <;> rw [hc] at hcell <;>
    first | exact Or.inl hcell | exact Or.inr ⟨_, by decide, hcell⟩

/-- Right-greedy predecessor factorization: for every non-identity cell `c ≠ .g1`, an element
`w : PositiveSingularBraidMonoid 3` belongs to `sb3MemCell c` if and only if `w = u * sb3Factor c`
for a (unique, by right cancellation) prefix `u` belonging either to `.g1` (`u = 1`) or to some
predecessor cell `j ∈ sb3Pred c`. -/
theorem sb3MemCell_iff_exists_pred {c : SB3Cell} (hc : c ≠ .g1)
    (w : PositiveSingularBraidMonoid 3) :
    sb3MemCell c w ↔
      ∃ u : PositiveSingularBraidMonoid 3,
        (sb3MemCell .g1 u ∨ ∃ j ∈ sb3Pred c, sb3MemCell j u) ∧ w = u * sb3Factor c := by
  cases c with
  | g1 => exact (hc rfl).elim
  | g2 =>
    simp only [pred_g2_iff, sb3Factor]; constructor
    · rintro ⟨⟨u, rfl⟩, _, hn5⟩
      exact ⟨u, fun ⟨z, hz⟩ ↦ hn5 ⟨z, by rw [hz]; simp [sb3Factor, mul_assoc]⟩, rfl⟩
    · rintro ⟨u, hn1, rfl⟩; refine ⟨⟨u, rfl⟩, ?_, ?_⟩
      · rintro ⟨v, hv⟩; rcases (mul_sigma0_eq_mul_sigma1_iff u v).mp hv with ⟨z, rfl, _⟩
        exact hn1 ⟨z * sigma 0, by simp [mul_assoc]⟩
      · rintro ⟨z, hz⟩; exact hn1 ⟨z, mul_right_cancel_three (by simpa [sb3Factor, mul_assoc]
          using hz)⟩
  | g3 =>
    simp only [pred_g3_iff, sb3Factor]; constructor
    · rintro ⟨⟨u, rfl⟩, _, hn4⟩
      exact ⟨u, fun ⟨z, hz⟩ ↦ hn4 ⟨z, by rw [hz]; simp [sb3Factor, mul_assoc]⟩, rfl⟩
    · rintro ⟨u, hn0, rfl⟩; refine ⟨⟨u, rfl⟩, ?_, ?_⟩
      · rintro ⟨v, hv⟩; rcases (mul_sigma0_eq_mul_sigma1_iff v u).mp hv.symm with ⟨z, _, rfl⟩
        exact hn0 ⟨z * sigma 1, by simp [mul_assoc]⟩
      · rintro ⟨z, hz⟩; exact hn0 ⟨z, mul_right_cancel_three (by simpa [sb3Factor, mul_assoc]
          using hz)⟩
  | g4 =>
    have hpred : sb3Pred .g4 = sb3Pred .g2 := rfl
    simp only [hpred, pred_g2_iff]; constructor
    · rintro ⟨⟨u, rfl⟩, hn6⟩; refine ⟨u, fun ⟨z, hz⟩ ↦ hn6 ⟨z, ?_⟩, rfl⟩
      rw [hz, sb3Factor, sb3Factor, sb3_sigma010]; simp [mul_assoc]
    · rintro ⟨u, hn1, rfl⟩; refine ⟨⟨u, rfl⟩, fun ⟨z, hz⟩ ↦ hn1 ⟨z, ?_⟩⟩
      rw [sb3Factor, sb3Factor, sb3_sigma010] at hz
      exact mul_right_cancel_three (mul_right_cancel_three (by simpa [mul_assoc] using hz))
  | g5 =>
    have hpred : sb3Pred .g5 = sb3Pred .g3 := rfl
    simp only [hpred, pred_g3_iff]; constructor
    · rintro ⟨⟨u, rfl⟩, hn6⟩
      exact ⟨u, fun ⟨z, hz⟩ ↦ hn6 ⟨z, by rw [hz]; simp [sb3Factor, mul_assoc]⟩, rfl⟩
    · rintro ⟨u, hn0, rfl⟩; refine ⟨⟨u, rfl⟩, fun ⟨z, hz⟩ ↦ hn0 ⟨z, ?_⟩⟩
      exact mul_right_cancel_three (mul_right_cancel_three
        (by simpa [sb3Factor, mul_assoc] using hz))
  | g6 => exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, pred_g6_true u, hu⟩, fun ⟨u, _, hu⟩ ↦ ⟨u, hu⟩⟩
  | g7 =>
    simp only [pred_g7_iff, sb3Factor]; constructor
    · rintro ⟨⟨u, rfl⟩, hn0, hn1⟩; refine ⟨u, ⟨?_, ?_⟩, rfl⟩
      · rintro ⟨z, rfl⟩; exact hn0 ⟨z * sing 0, by rw [mul_assoc, ← sb3_comm0, ← mul_assoc]⟩
      · rintro ⟨z, rfl⟩; exact hn1 ⟨z * sing 1 * sigma 0, by
          rw [mul_assoc z, sb3_mixed01]; simp [mul_assoc]⟩
    · rintro ⟨u, ⟨hn0, hn4⟩, rfl⟩; refine ⟨⟨u, rfl⟩, ?_, ?_⟩
      · rintro ⟨v, hv⟩; rcases (mul_sing0_eq_mul_sigma0_iff u v).mp hv with ⟨z, rfl, _⟩
        exact hn0 ⟨z, rfl⟩
      · rintro ⟨v, hv⟩; rcases (mul_sing0_eq_mul_sigma1_iff u v).mp hv with ⟨z, rfl, _⟩
        exact hn4 ⟨z, rfl⟩
  | g8 =>
    simp only [pred_g8_iff, sb3Factor]; constructor
    · rintro ⟨⟨u, rfl⟩, hn0, hn1⟩; refine ⟨u, ⟨?_, ?_⟩, rfl⟩
      · rintro ⟨z, rfl⟩; exact hn1 ⟨z * sing 1, by rw [mul_assoc, ← sb3_comm1, ← mul_assoc]⟩
      · rintro ⟨z, rfl⟩; exact hn0 ⟨z * sing 0 * sigma 1, by
          rw [mul_assoc z, sb3_mixed10]; simp [mul_assoc]⟩
    · rintro ⟨u, ⟨hn1, hn5⟩, rfl⟩; refine ⟨⟨u, rfl⟩, ?_, ?_⟩
      · rintro ⟨v, hv⟩; rcases (mul_sing1_eq_mul_sigma0_iff u v).mp hv with ⟨z, rfl, _⟩
        exact hn5 ⟨z, rfl⟩
      · rintro ⟨v, hv⟩; rcases (mul_sing1_eq_mul_sigma1_iff u v).mp hv with ⟨z, rfl, _⟩
        exact hn1 ⟨z, rfl⟩

end Papers.arxiv_2311_00881
