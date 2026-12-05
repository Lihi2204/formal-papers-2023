module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Jipsen, Jaš Šemrl, "Representable and
   diagonally representable weakening relation algebras", arXiv:2301.02213 (v1),
   https://arxiv.org/abs/2301.02213. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02213.DiagGameCompleteness
public import PaperLib.ModelTheory.UniversalAlgebra.Variety

import PaperLib.ModelTheory.UniversalAlgebra.Subdirect

/-!
# Equational Basis and Discriminator Variety for Representable Diagonal Weakening Relation Algebras

Formalization of Corollary 2 and the equational characterization of representable diagonal
weakening relation algebras from Section 5 of Peter Jipsen and Jaš Šemrl,
*Representable and diagonally representable weakening relation algebras* (`arXiv:2301.02213v1`).

## Main declarations

- `isEquationalVariety_representableDiagonalWkRAClass`: the class of representable diagonal
  weakening relation algebras is an equational variety axiomatized by the base algebraic equations
  and the finite-horizon diagonal representation game equations.
- `isDiscriminatorVariety_representableDiagonalWkRAClass`: Corollary 2 (`main.tex:671-677`),
  establishing that `representableDiagonalWkRAClass` is a discriminator variety witnessed by
  `diagDiscriminatorTerm`.
- `weakeningRel_punit_mem_representableDiagonalWkRAClass`: non-vacuity witness showing
  `WeakeningRel PUnit.{u + 1}` is nontrivial, diagonally representable, and belongs to
  `representableDiagonalWkRAClass.{u}`.

## Source correspondence

From `main.tex` (`arXiv:2301.02213v1`), Section 5
(`main.tex:671-677`):
- `isEquationalVariety_representableDiagonalWkRAClass`: congruence decomposition on subdirectly
  irreducible models via central elements `⊤ * s * ⊤`, completeness of the finite-horizon game
  equations (`exists_discrete_hom_separating`), and Birkhoff's subdirect representation theorem.
- `isDiscriminatorVariety_representableDiagonalWkRAClass`: Corollary 2 (`main.tex:671-677`),
  combining the equational variety characterization with the ternary discriminator term
  `diagDiscriminatorTerm` on subdirectly irreducible members.
-/

namespace Papers.arxiv_2301_02213

open FirstOrder FirstOrder.Language

universe u

public section

private def localDiagGameFinEquation (n : ℕ) : wkRALang.FinEquation :=
  ⟨2 + 2 * n, (diagGameRootFormula n).toTerm, wkTermTop⟩

private def localBasicAlgEquations : Set wkRALang.FinEquation :=
  { ⟨3, wkTermSup (wkTermSup (Term.var 0) (Term.var 1)) (Term.var 2),
        wkTermSup (Term.var 0) (wkTermSup (Term.var 1) (Term.var 2))⟩,
    ⟨2, wkTermSup (Term.var 0) (Term.var 1), wkTermSup (Term.var 1) (Term.var 0)⟩,
    ⟨1, wkTermSup (Term.var 0) (Term.var 0), Term.var 0⟩,
    ⟨3, wkTermInf (wkTermInf (Term.var 0) (Term.var 1)) (Term.var 2),
        wkTermInf (Term.var 0) (wkTermInf (Term.var 1) (Term.var 2))⟩,
    ⟨2, wkTermInf (Term.var 0) (Term.var 1), wkTermInf (Term.var 1) (Term.var 0)⟩,
    ⟨1, wkTermInf (Term.var 0) (Term.var 0), Term.var 0⟩,
    ⟨2, wkTermSup (Term.var 0) (wkTermInf (Term.var 0) (Term.var 1)), Term.var 0⟩,
    ⟨2, wkTermInf (Term.var 0) (wkTermSup (Term.var 0) (Term.var 1)), Term.var 0⟩,
    ⟨3, wkTermInf (wkTermSup (Term.var 0) (Term.var 1)) (wkTermSup (Term.var 0) (Term.var 2)),
        wkTermSup (Term.var 0) (wkTermInf (Term.var 1) (Term.var 2))⟩,
    ⟨1, wkTermSup wkTermBot (Term.var 0), Term.var 0⟩,
    ⟨1, wkTermInf wkTermTop (Term.var 0), Term.var 0⟩,
    ⟨3, wkTermMul (wkTermMul (Term.var 0) (Term.var 1)) (Term.var 2),
        wkTermMul (Term.var 0) (wkTermMul (Term.var 1) (Term.var 2))⟩,
    ⟨4, wkTermMul (wkTermSup (Term.var 0) (Term.var 1)) (wkTermSup (Term.var 2) (Term.var 3)),
        wkTermSup
          (wkTermSup (wkTermMul (Term.var 0) (Term.var 2)) (wkTermMul (Term.var 0) (Term.var 3)))
          (wkTermSup (wkTermMul (Term.var 1) (Term.var 2))
            (wkTermMul (Term.var 1) (Term.var 3)))⟩,
    ⟨1, wkTermMul (Term.var 0) wkTermBot, wkTermBot⟩,
    ⟨1, wkTermMul wkTermBot (Term.var 0), wkTermBot⟩,
    ⟨1, wkTermMul (Term.var 0) wkTermOne, Term.var 0⟩,
    ⟨1, wkTermMul wkTermOne (Term.var 0), Term.var 0⟩,
    ⟨1, wkTermTilde (wkTermTilde (Term.var 0)), Term.var 0⟩,
    ⟨2, wkTermTilde (wkTermInf (Term.var 0) (Term.var 1)),
        wkTermSup (wkTermTilde (Term.var 0)) (wkTermTilde (Term.var 1))⟩,
    ⟨0, wkTermInf wkTermOne (wkTermTilde wkTermOne), wkTermBot⟩,
    ⟨1, wkTermInf (Term.var 0) (wkTermMul (wkTermMul wkTermTop (Term.var 0)) wkTermTop),
        Term.var 0⟩,
    ⟨1, wkTermInf (wkTermMul (wkTermMul wkTermTop (Term.var 0)) wkTermTop)
          (wkTermTilde (wkTermMul (wkTermMul wkTermTop (Term.var 0)) wkTermTop)),
        wkTermBot⟩,
    ⟨1, wkTermSup (wkTermMul (wkTermMul wkTermTop (Term.var 0)) wkTermTop)
          (wkTermTilde (wkTermMul (wkTermMul wkTermTop (Term.var 0)) wkTermTop)),
        wkTermTop⟩,
    ⟨1, wkTermMul (wkTermMul wkTermTop
          (wkTermTilde (wkTermMul (wkTermMul wkTermTop (Term.var 0)) wkTermTop))) wkTermTop,
        wkTermTilde (wkTermMul (wkTermMul wkTermTop (Term.var 0)) wkTermTop)⟩,
    ⟨1, termDelta (Term.var 0) (Term.var 0), wkTermBot⟩,
    ⟨2, wkTermInf (wkTermTilde (termDelta (Term.var 0) (Term.var 1))) (Term.var 0),
        wkTermInf (wkTermTilde (termDelta (Term.var 0) (Term.var 1))) (Term.var 1)⟩ }

private def localDiagWkRAFinEquations : Set wkRALang.FinEquation :=
  localBasicAlgEquations ∪ Set.range localDiagGameFinEquation

private def LocalIsRealizable {X : Type u} [PartialOrder X] {m V : ℕ}
    (labels : List (TermNetLabel m V)) (v : Fin V → WeakeningRel X) : Prop :=
  ∃ p : Fin m → X, ∀ e ∈ labels, (p e.1, p e.2.1) ∈ e.2.2.realize v

private lemma localDiagGameFormula_sound_on_weakeningRel {X : Type u} [PartialOrder X]
    (hdisc : ∀ x y : X, x ≤ y ↔ x = y) :
    ∀ (n V m : ℕ) (labels : List (TermNetLabel m V)) (v : Fin (V + 2 * n) → WeakeningRel X),
      LocalIsRealizable labels (v ∘ Fin.castLE (by omega)) →
        (diagGameFormula n V m labels).eval (WeakeningRel X) v
  | 0, V, m, labels, v, ⟨p, hp⟩ => by
    rw [diagGameFormula_zero, eval_qfAndList]
    intro φ hφ
    rw [List.mem_flatMap] at hφ; obtain ⟨e₁, he₁, hφ⟩ := hφ
    rw [List.mem_filterMap] at hφ; obtain ⟨e₂, he₂, hφ⟩ := hφ
    split_ifs at hφ with hidx
    obtain ⟨rfl⟩ := Option.some.inj hφ
    rw [eval_neg, eval_eq]
    intro heq
    have h1 := hp e₁ he₁
    have h2 := hp e₂ he₂
    have hv : (v ∘ Fin.castLE (by omega)) = v := funext fun k ↦ congrArg v (Fin.ext rfl)
    rw [hv] at h1 h2
    rw [heq, realize_wkTermTilde, WeakeningRel.mem_tilde] at h1
    rw [hidx.1, hidx.2] at h1
    exact h1 h2
  | n + 1, V, m, labels, v, ⟨p, hp⟩ => by
    rw [diagGameFormula_succ, eval_qfAndList]
    have hEq : (V + 2) + 2 * n = V + 2 * (n + 1) := by omega
    let v₂ : Fin (V + 2) → WeakeningRel X := v ∘ Fin.castLE (by omega)
    let v' : Fin ((V + 2) + 2 * n) → WeakeningRel X := v ∘ Fin.cast hEq
    have hv' : (v' ∘ Fin.castLE (by omega)) = v₂ :=
      funext fun k ↦ congrArg v (Fin.ext rfl)
    have hp_v₂ : ∀ e ∈ labels, (p e.1, p e.2.1) ∈ e.2.2.realize (v₂ ∘ Fin.castAdd 2) := by
      intro e he
      have hc : (v₂ ∘ Fin.castAdd 2) = (v ∘ Fin.castLE (by omega)) :=
        funext fun k ↦ congrArg v (Fin.ext rfl)
      rw [hc]; exact hp e he
    have hp₀ : ∀ e ∈ labels.map liftLabel, (p e.1, p e.2.1) ∈ e.2.2.realize v₂ := by
      intro e he; rw [List.mem_map] at he; obtain ⟨e', he', rfl⟩ := he
      simpa [liftLabel_def, Term.realize_relabel] using hp_v₂ e' he'
    intro φ hφ
    simp only [List.mem_append] at hφ
    rcases hφ with (((hjoin | hinv) | hcomp) | hsym) | hwit
    · rw [List.mem_map] at hjoin
      obtain ⟨e, he, rfl⟩ := hjoin
      rw [eval_imp, eval_eq, eval_or]
      intro hle
      have hmem : (p e.1, p e.2.1) ∈
          ((e.2.2.relabel (Fin.castAdd 2)).relabel (Fin.castLE (by omega))).realize v := by
        simpa [v₂, Term.realize_relabel, Function.comp_assoc] using hp_v₂ e he
      rw [← hle, realize_wkTermInf, realize_wkTermSup, WeakeningRel.mem_inf] at hmem
      rcases (WeakeningRel.mem_sup _ _ _).mp hmem.2 with h0 | h1
      · left; rw [eval_cast]
        refine localDiagGameFormula_sound_on_weakeningRel hdisc n (V + 2) m _ v'
          ⟨p, fun e' he' ↦ ?_⟩
        rw [hv']; rcases List.mem_cons.mp he' with rfl | he'
        · simpa [v₂, Term.realize_relabel, Function.comp_assoc] using h0
        · exact hp₀ e' he'
      · right; rw [eval_cast]
        refine localDiagGameFormula_sound_on_weakeningRel hdisc n (V + 2) m _ v'
          ⟨p, fun e' he' ↦ ?_⟩
        rw [hv']; rcases List.mem_cons.mp he' with rfl | he'
        · simpa [v₂, Term.realize_relabel, Function.comp_assoc] using h1
        · exact hp₀ e' he'
    · rw [List.mem_flatMap] at hinv; obtain ⟨i, _, hinv⟩ := hinv
      rw [List.mem_map] at hinv; obtain ⟨j, _, rfl⟩ := hinv
      rw [eval_or]
      by_cases hmem : (p i, p j) ∈ v₂ (Fin.natAdd V 0)
      · left; rw [eval_cast]
        refine localDiagGameFormula_sound_on_weakeningRel hdisc n (V + 2) m _ v'
          ⟨p, fun e' he' ↦ ?_⟩
        rw [hv']; rcases List.mem_cons.mp he' with rfl | he'; exacts [hmem, hp₀ e' he']
      · right; rw [eval_cast]
        refine localDiagGameFormula_sound_on_weakeningRel hdisc n (V + 2) m _ v'
          ⟨p, fun e' he' ↦ ?_⟩
        rw [hv']; rcases List.mem_cons.mp he' with rfl | he'
        · simpa [realize_wkTermTilde, WeakeningRel.mem_tilde] using hmem
        · exact hp₀ e' he'
    · rw [List.mem_flatMap] at hcomp; obtain ⟨e₁, he₁, hcomp⟩ := hcomp
      rw [List.mem_filterMap] at hcomp; obtain ⟨e₂, he₂, hcomp⟩ := hcomp
      split_ifs at hcomp with hmid; obtain ⟨rfl⟩ := Option.some.inj hcomp
      rw [eval_cast]
      refine localDiagGameFormula_sound_on_weakeningRel hdisc n (V + 2) m _ v'
        ⟨p, fun e' he' ↦ ?_⟩
      rw [hv']; rcases List.mem_cons.mp he' with rfl | he'
      · simp only [realize_wkTermMul, Term.realize_relabel, WeakeningRel.mem_mul]
        exact ⟨p e₁.2.1, hp_v₂ e₁ he₁, hmid ▸ hp_v₂ e₂ he₂⟩
      · exact hp₀ e' he'
    · rw [List.mem_map] at hsym
      obtain ⟨e, he, rfl⟩ := hsym
      rw [eval_imp, eval_eq]
      intro heq1; rw [eval_cast]
      refine localDiagGameFormula_sound_on_weakeningRel hdisc n (V + 2) m _ v'
        ⟨p, fun e' he' ↦ ?_⟩
      rw [hv']; rcases List.mem_cons.mp he' with rfl | he'
      · have hmem : (p e.1, p e.2.1) ∈
            ((e.2.2.relabel (Fin.castAdd 2)).relabel (Fin.castLE (by omega))).realize v := by
          simpa [v₂, Term.realize_relabel, Function.comp_assoc] using hp_v₂ e he
        rw [heq1, realize_wkTermOne, WeakeningRel.mem_one, hdisc] at hmem
        simp only [realize_wkTermOne, WeakeningRel.mem_one]
        exact le_of_eq hmem.symm
      · exact hp₀ e' he'
    · rw [List.mem_map] at hwit
      obtain ⟨e, he, rfl⟩ := hwit
      rw [eval_imp, eval_eq, eval_or]
      intro heqMul
      have hmem : (p e.1, p e.2.1) ∈
          ((e.2.2.relabel (Fin.castAdd 2)).relabel (Fin.castLE (by omega))).realize v := by
        simpa [v₂, Term.realize_relabel, Function.comp_assoc] using hp_v₂ e he
      rw [heqMul, realize_wkTermMul, WeakeningRel.mem_mul] at hmem
      obtain ⟨z, hxz, hzy⟩ := hmem
      right; rw [eval_cast]
      refine localDiagGameFormula_sound_on_weakeningRel hdisc n (V + 2) (m + 1) _ v'
        ⟨Fin.snoc p z, fun e' he' ↦ ?_⟩
      rw [hv']; simp only [List.mem_cons, List.mem_append, List.mem_map] at he'
      rcases he' with rfl | rfl | hfresh | ⟨e'', he'', rfl⟩
      · simpa [v₂, Fin.snoc_castSucc, Fin.snoc_last, Term.realize_relabel,
          Function.comp_assoc] using hxz
      · simpa [v₂, Fin.snoc_castSucc, Fin.snoc_last, Term.realize_relabel,
          Function.comp_assoc] using hzy
      · simp only [freshNodeLabels_def, List.mem_cons, List.mem_flatMap] at hfresh
        rcases hfresh with rfl | ⟨k, _, hpair⟩
        · simp
        · simp only [List.not_mem_nil, or_false] at hpair
          rcases hpair with rfl | rfl <;> simp
      · obtain ⟨a, ha, rfl⟩ := he''
        simpa [extendNodeLabel_def, Fin.snoc_castSucc] using
          hp₀ (liftLabel a) (List.mem_map.mpr ⟨a, ha, rfl⟩)

private lemma weakeningRel_satisfies_localDiagWkRAFinEquations {X : Type u} [PartialOrder X]
    (hdisc : ∀ x y : X, x ≤ y ↔ x = y) :
    ∀ e ∈ localDiagWkRAFinEquations, SatisfiesEquation (WeakeningRel X) e.2.1 e.2.2 := by
  have hrepW : IsRepresentableDiagonal (WeakeningRel X) :=
    (isRepresentableDiagonal_def (WeakeningRel X)).mpr
      ⟨X, ‹_›, CyclicInvolutiveUnitalDLatticeMagma.Hom.id, ⟨Function.injective_id,
        ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩, hdisc⟩
  intro e he
  rcases he with hbasic | ⟨n, rfl⟩
  · simp only [localBasicAlgEquations, Set.mem_insert_iff, Set.mem_singleton_iff] at hbasic
    rcases hbasic with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [satisfiesEquation_iff]; intro v; dsimp only
    · simp only [realize_wkTermSup, sup_assoc]
    · simp only [realize_wkTermSup, sup_comm]
    · simp only [realize_wkTermSup, sup_idem]
    · simp only [realize_wkTermInf, inf_assoc]
    · simp only [realize_wkTermInf, inf_comm]
    · simp only [realize_wkTermInf, inf_idem]
    · simp only [realize_wkTermSup, realize_wkTermInf, sup_inf_self]
    · simp only [realize_wkTermSup, realize_wkTermInf, inf_sup_self]
    · simp only [realize_wkTermSup, realize_wkTermInf]
      exact (@sup_inf_left (WeakeningRel X) _ _ _ _).symm
    · simp only [realize_wkTermSup, realize_wkTermBot, bot_sup_eq]
    · simp only [realize_wkTermInf, realize_wkTermTop, top_inf_eq]
    · simp only [realize_wkTermMul, WeakeningRel.mul_assoc]
    · simp only [realize_wkTermMul, realize_wkTermSup,
        CyclicInvolutiveUnitalDLatticeMagma.sup_mul_sup, sup_assoc]
    · simp only [realize_wkTermMul, realize_wkTermBot, CyclicInvolutiveUnitalDLatticeMagma.mul_bot]
    · simp only [realize_wkTermMul, realize_wkTermBot, CyclicInvolutiveUnitalDLatticeMagma.bot_mul]
    · simp only [realize_wkTermMul, realize_wkTermOne, CyclicInvolutiveUnitalDLatticeMagma.mul_one]
    · simp only [realize_wkTermMul, realize_wkTermOne, CyclicInvolutiveUnitalDLatticeMagma.one_mul]
    · simp only [realize_wkTermTilde, CyclicInvolutiveUnitalDLatticeMagma.tilde_tilde]
    · simp only [realize_wkTermTilde, realize_wkTermInf, realize_wkTermSup,
        CyclicInvolutiveUnitalDLatticeMagma.tilde_inf]
    · simp only [realize_wkTermInf, realize_wkTermOne, realize_wkTermTilde, realize_wkTermBot]
      ext ⟨x, y⟩
      change (x, y) ∈ (1 : WeakeningRel X) ⊓ ~(1 : WeakeningRel X) ↔
        (x, y) ∈ (⊥ : WeakeningRel X)
      simp only [WeakeningRel.mem_inf, WeakeningRel.mem_one, WeakeningRel.mem_tilde,
        WeakeningRel.mem_bot, hdisc]
      exact ⟨fun ⟨h1, h2⟩ ↦ h2 h1.symm, False.elim⟩
    · simp only [realize_wkTermInf, realize_wkTermMul, realize_wkTermTop, Term.realize_var]
      ext ⟨x, y⟩
      change (x, y) ∈ v 0 ⊓ (⊤ * v 0 * ⊤) ↔ (x, y) ∈ v 0
      simp only [WeakeningRel.mem_inf, WeakeningRel.mem_mul, WeakeningRel.mem_top, true_and,
        and_iff_left_iff_imp]
      exact fun hxy ↦ ⟨y, ⟨x, hxy⟩, trivial⟩
    · simp only [realize_wkTermInf, realize_wkTermMul, realize_wkTermTop, realize_wkTermTilde,
        realize_wkTermBot, Term.realize_var]
      ext ⟨x, y⟩
      change (x, y) ∈ (⊤ * v 0 * ⊤) ⊓ ~(⊤ * v 0 * ⊤) ↔ (x, y) ∈ (⊥ : WeakeningRel X)
      simp only [WeakeningRel.mem_inf, WeakeningRel.mem_mul, WeakeningRel.mem_top,
        WeakeningRel.mem_tilde, WeakeningRel.mem_bot, true_and, iff_false, not_and, not_not]
      rintro ⟨b, ⟨a, hab⟩, _⟩
      exact ⟨b, ⟨a, hab⟩, trivial⟩
    · simp only [realize_wkTermSup, realize_wkTermMul, realize_wkTermTop, realize_wkTermTilde,
        Term.realize_var]
      ext ⟨x, y⟩
      change (x, y) ∈ (⊤ * v 0 * ⊤) ⊔ ~(⊤ * v 0 * ⊤) ↔ (x, y) ∈ (⊤ : WeakeningRel X)
      simp only [WeakeningRel.mem_sup, WeakeningRel.mem_mul, WeakeningRel.mem_top,
        WeakeningRel.mem_tilde, true_and, iff_true]
      by_cases hex : ∃ a b : X, (a, b) ∈ v 0
      · obtain ⟨a, b, hab⟩ := hex
        exact Or.inl ⟨b, ⟨a, hab⟩, trivial⟩
      · right
        push Not at hex
        rintro ⟨b, ⟨a, hab⟩, _⟩
        exact hex a b hab
    · simp only [realize_wkTermMul, realize_wkTermTop, realize_wkTermTilde, Term.realize_var]
      ext ⟨x, y⟩
      change (x, y) ∈ ⊤ * ~(⊤ * v 0 * ⊤) * ⊤ ↔ (x, y) ∈ ~(⊤ * v 0 * ⊤)
      simp only [WeakeningRel.mem_mul, WeakeningRel.mem_top, WeakeningRel.mem_tilde, true_and]
      refine ⟨fun ⟨_, ⟨a, h⟩, _⟩ ⟨b, ⟨c, hab⟩, _⟩ ↦ h ⟨b, ⟨c, hab⟩, trivial⟩, fun h ↦ ?_⟩
      by_cases hex : ∃ a b : X, (a, b) ∈ v 0
      · obtain ⟨a, b, hab⟩ := hex
        exact absurd ⟨b, ⟨a, hab⟩, trivial⟩ h
      · exact ⟨y, ⟨x, fun ⟨b, ⟨a, hab⟩, _⟩ ↦ hex ⟨a, b, hab⟩⟩, trivial⟩
    · rw [realize_termDelta, realize_wkTermBot]
      exact algDelta_eq_bot_of_eq hrepW rfl
    · simp only [realize_wkTermInf, realize_wkTermTilde, realize_termDelta, Term.realize_var]
      by_cases hnt : Nontrivial (WeakeningRel X)
      · by_cases heq : v 0 = v 1
        · rw [heq]
        · have htop := algDelta_eq_top_of_ne hrepW heq
          simp [htop]
      · rw [not_nontrivial_iff_subsingleton] at hnt; exact Subsingleton.elim _ _
  · dsimp only [localDiagGameFinEquation]
    rw [satisfiesEquation_iff]; intro v
    rw [realize_wkTermTop]
    by_cases hnt : Nontrivial (WeakeningRel X)
    · rw [realize_toTerm_eq_top_iff (isDiscriminatorTermOn_of_representableDiagonal hrepW)]
      rw [diagGameRootFormula_def, eval_imp, eval_neg, eval_eq, eval_or]
      intro hnot
      simp only [realize_wkTermInf, Term.realize_var] at hnot
      let a := v ⟨0, by omega⟩
      let b := v ⟨1, by omega⟩
      have hv0 : v (Fin.castLE (by omega) (0 : Fin 2)) = a := rfl
      have hv1 : v (Fin.castLE (by omega) (1 : Fin 2)) = b := rfl
      have hsub : ¬ ((a : Set (X × X)) ⊆ b) := fun hsub ↦ hnot <| SetLike.ext fun ⟨x, y⟩ ↦
        ⟨fun h1 ↦ (WeakeningRel.mem_inf _ _ _).mp h1 |>.1,
         fun h1 ↦ (WeakeningRel.mem_inf _ _ _).mpr ⟨h1, hsub h1⟩⟩
      rw [Set.not_subset] at hsub; obtain ⟨⟨x, y⟩, hxa, hxb⟩ := hsub
      by_cases hxy : x = y
      · left; refine localDiagGameFormula_sound_on_weakeningRel hdisc n 2 1 initLabels1 v
          ⟨fun _ ↦ x, fun e he ↦ ?_⟩
        simp only [initLabels1_def, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · simp
        · simp
        · simpa [hv0, hxy] using hxa
        · simpa [hv1, hxy, realize_wkTermTilde, WeakeningRel.mem_tilde] using hxb
      · right; refine localDiagGameFormula_sound_on_weakeningRel hdisc n 2 2 initLabels2 v
          ⟨![x, y], fun e he ↦ ?_⟩
        simp only [initLabels2_def, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            realize_wkTermOne, realize_wkTermTop, realize_wkTermTilde, Term.realize_var,
            WeakeningRel.mem_one, WeakeningRel.mem_top, WeakeningRel.mem_tilde, hdisc]
        · exact hxa
        · exact hxb
    · rw [not_nontrivial_iff_subsingleton] at hnt; exact Subsingleton.elim _ _

@[instance_reducible]
private def structureOfModelsBasic {α : Type u} [str : wkRALang.Structure α]
    (hM : ∀ e ∈ localBasicAlgEquations, SatisfiesEquation α e.2.1 e.2.2) :
    CyclicInvolutiveUnitalDLatticeMagma α :=
  have heq : ∀ e ∈ localBasicAlgEquations,
      ∀ v : Fin e.1 → α, e.2.1.realize v = e.2.2.realize v :=
    fun e he ↦ satisfiesEquation_iff.mp (hM e he)
  have h1 : ∀ t₁ t₂ : wkRALang.Term (Fin 1), ⟨1, t₁, t₂⟩ ∈ localBasicAlgEquations →
      ∀ a : α, t₁.realize ![a] = t₂.realize ![a] := fun t₁ t₂ hm a ↦ heq ⟨1, t₁, t₂⟩ hm ![a]
  have h2 : ∀ t₁ t₂ : wkRALang.Term (Fin 2), ⟨2, t₁, t₂⟩ ∈ localBasicAlgEquations →
      ∀ a b : α, t₁.realize ![a, b] = t₂.realize ![a, b] :=
    fun t₁ t₂ hm a b ↦ heq ⟨2, t₁, t₂⟩ hm ![a, b]
  have h3 : ∀ t₁ t₂ : wkRALang.Term (Fin 3), ⟨3, t₁, t₂⟩ ∈ localBasicAlgEquations →
      ∀ a b c : α, t₁.realize ![a, b, c] = t₂.realize ![a, b, c] :=
    fun t₁ t₂ hm a b c ↦ heq ⟨3, t₁, t₂⟩ hm ![a, b, c]
  let supOp (a b : α) := str.funMap WkRAFunc.sup ![a, b]
  let infOp (a b : α) := str.funMap WkRAFunc.inf ![a, b]
  let mulOp (a b : α) := str.funMap WkRAFunc.mul ![a, b]
  let tildeOp (a : α) := str.funMap WkRAFunc.tilde ![a]
  let botOp := str.funMap WkRAFunc.bot Fin.elim0
  let topOp := str.funMap WkRAFunc.top Fin.elim0
  let oneOp := str.funMap WkRAFunc.one Fin.elim0
  have hbot : ∀ {β : Type} (v : β → α), (wkTermBot : wkRALang.Term β).realize v = botOp :=
    fun v ↦ congrArg (str.funMap WkRAFunc.bot) (Subsingleton.elim _ _)
  have htop : ∀ {β : Type} (v : β → α), (wkTermTop : wkRALang.Term β).realize v = topOp :=
    fun v ↦ congrArg (str.funMap WkRAFunc.top) (Subsingleton.elim _ _)
  have hone : ∀ {β : Type} (v : β → α), (wkTermOne : wkRALang.Term β).realize v = oneOp :=
    fun v ↦ congrArg (str.funMap WkRAFunc.one) (Subsingleton.elim _ _)
  have htilde : ∀ {β : Type} (t : wkRALang.Term β) (v : β → α),
      (wkTermTilde t).realize v = tildeOp (t.realize v) :=
    fun t v ↦ congrArg (str.funMap WkRAFunc.tilde) (funext fun i ↦ by
      fin_cases i
      rfl)
  have hinf : ∀ {β : Type} (s t : wkRALang.Term β) (v : β → α),
      (wkTermInf s t).realize v = infOp (s.realize v) (t.realize v) :=
    fun s t v ↦ congrArg (str.funMap WkRAFunc.inf) (funext fun i ↦ by fin_cases i <;> rfl)
  have hsup : ∀ {β : Type} (s t : wkRALang.Term β) (v : β → α),
      (wkTermSup s t).realize v = supOp (s.realize v) (t.realize v) :=
    fun s t v ↦ congrArg (str.funMap WkRAFunc.sup) (funext fun i ↦ by fin_cases i <;> rfl)
  have hmul : ∀ {β : Type} (s t : wkRALang.Term β) (v : β → α),
      (wkTermMul s t).realize v = mulOp (s.realize v) (t.realize v) :=
    fun s t v ↦ congrArg (str.funMap WkRAFunc.mul) (funext fun i ↦ by fin_cases i <;> rfl)
  have hcommS : ∀ a b, supOp a b = supOp b a := fun a b ↦ by
    have h := h2 (wkTermSup (Term.var 0) (Term.var 1)) (wkTermSup (Term.var 1) (Term.var 0))
      (by simp [localBasicAlgEquations]) a b
    simpa only [hsup, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  have hcommI : ∀ a b, infOp a b = infOp b a := fun a b ↦ by
    have h := h2 (wkTermInf (Term.var 0) (Term.var 1)) (wkTermInf (Term.var 1) (Term.var 0))
      (by simp [localBasicAlgEquations]) a b
    simpa only [hinf, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  have hassocS : ∀ a b c, supOp (supOp a b) c = supOp a (supOp b c) := fun a b c ↦ by
    have h := h3
      (wkTermSup (wkTermSup (Term.var 0) (Term.var 1)) (Term.var 2))
      (wkTermSup (Term.var 0) (wkTermSup (Term.var 1) (Term.var 2)))
      (by simp [localBasicAlgEquations]) a b c
    simpa only [hsup, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
  have hidemS : ∀ a, supOp a a = a := fun a ↦ by
    have h := h1 (wkTermSup (Term.var 0) (Term.var 0)) (Term.var 0)
      (by simp [localBasicAlgEquations]) a
    simpa only [hsup, Term.realize_var, Matrix.cons_val_zero] using h
  have habsSI : ∀ a b, supOp a (infOp a b) = a := fun a b ↦ by
    have h := h2 (wkTermSup (Term.var 0) (wkTermInf (Term.var 0) (Term.var 1))) (Term.var 0)
      (by simp [localBasicAlgEquations]) a b
    simpa only [hsup, hinf, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  have habsIS : ∀ a b, infOp a (supOp a b) = a := fun a b ↦ by
    have h := h2 (wkTermInf (Term.var 0) (wkTermSup (Term.var 0) (Term.var 1))) (Term.var 0)
      (by simp [localBasicAlgEquations]) a b
    simpa only [hinf, hsup, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  { sup := supOp
    inf := infOp
    le := fun a b ↦ supOp a b = b
    le_refl := hidemS
    le_trans := fun a b c hab hbc ↦ by rw [← hbc, ← hassocS, hab, hbc]
    le_antisymm := fun a b hab hba ↦ hba.symm.trans ((hcommS b a).trans hab)
    le_sup_left := fun a b ↦ by rw [← hassocS, hidemS]
    le_sup_right := fun a b ↦ by rw [hcommS a b, ← hassocS, hidemS]
    sup_le := fun a b c hac hbc ↦ by rw [hassocS, hbc, hac]
    inf_le_left := fun a b ↦ (hcommS _ a).trans (habsSI a b)
    inf_le_right := fun a b ↦ by rw [hcommI, hcommS, habsSI]
    le_inf := fun a b c hab hac ↦ by
      have hinfEq : ∀ x y, supOp x y = y → infOp x y = x := fun x y hxy ↦ by
        have := habsIS x y
        rwa [hxy] at this
      have hassocI : infOp (infOp a b) c = infOp a (infOp b c) := by
        have h := h3
          (wkTermInf (wkTermInf (Term.var 0) (Term.var 1)) (Term.var 2))
          (wkTermInf (Term.var 0) (wkTermInf (Term.var 1) (Term.var 2)))
          (by simp [localBasicAlgEquations]) a b c
        simpa only [hinf, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
      have h1' : infOp a (infOp b c) = a := by
        rw [← hassocI, hinfEq a b hab, hinfEq a c hac]
      change supOp a (infOp b c) = infOp b c
      calc supOp a (infOp b c) = supOp (infOp b c) a := hcommS a (infOp b c)
        _ = supOp (infOp b c) (infOp a (infOp b c)) := by rw [h1']
        _ = supOp (infOp b c) (infOp (infOp b c) a) := by rw [hcommI a (infOp b c)]
        _ = infOp b c := habsSI (infOp b c) a
    le_sup_inf := fun a b c ↦ by
      have hdist := h3
        (wkTermInf (wkTermSup (Term.var 0) (Term.var 1)) (wkTermSup (Term.var 0) (Term.var 2)))
        (wkTermSup (Term.var 0) (wkTermInf (Term.var 1) (Term.var 2)))
        (by simp [localBasicAlgEquations]) a b c
      simp only [hinf, hsup, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hdist
      change supOp (infOp (supOp a b) (supOp a c)) (supOp a (infOp b c)) = supOp a (infOp b c)
      rw [hdist, hidemS]
    top := topOp
    bot := botOp
    le_top := fun a ↦ by
      have htopInf : infOp topOp a = a := by
        have h := h1 (wkTermInf wkTermTop (Term.var 0)) (Term.var 0)
          (by simp [localBasicAlgEquations]) a
        simpa only [hinf, htop, Term.realize_var, Matrix.cons_val_zero] using h
      change supOp a topOp = topOp
      rw [← hcommS, ← htopInf]
      exact habsSI _ a
    bot_le := fun a ↦ by
      have h := h1 (wkTermSup wkTermBot (Term.var 0)) (Term.var 0)
        (by simp [localBasicAlgEquations]) a
      simpa only [hsup, hbot, Term.realize_var, Matrix.cons_val_zero] using h
    mul := mulOp
    one := oneOp
    tilde := tildeOp
    sup_mul_sup := fun s t u v ↦ by
      have h := heq ⟨4, wkTermMul (wkTermSup (Term.var 0) (Term.var 1))
        (wkTermSup (Term.var 2) (Term.var 3)),
        wkTermSup
          (wkTermSup (wkTermMul (Term.var 0) (Term.var 2)) (wkTermMul (Term.var 0) (Term.var 3)))
          (wkTermSup (wkTermMul (Term.var 1) (Term.var 2))
            (wkTermMul (Term.var 1) (Term.var 3)))⟩
        (by simp [localBasicAlgEquations]) ![s, t, u, v]
      simp only [hmul, hsup, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at h
      exact h.trans (hassocS (supOp (mulOp s u) (mulOp s v)) (mulOp t u) (mulOp t v)).symm
    mul_bot := fun s ↦ by
      have h := h1 (wkTermMul (Term.var 0) wkTermBot) wkTermBot
        (by simp [localBasicAlgEquations]) s
      simp only [hmul, hbot, Term.realize_var, Matrix.cons_val_zero] at h
      exact h
    bot_mul := fun s ↦ by
      have h := h1 (wkTermMul wkTermBot (Term.var 0)) wkTermBot
        (by simp [localBasicAlgEquations]) s
      simp only [hmul, hbot, Term.realize_var, Matrix.cons_val_zero] at h
      exact h
    mul_one := fun s ↦ by
      have h := h1 (wkTermMul (Term.var 0) wkTermOne) (Term.var 0)
        (by simp [localBasicAlgEquations]) s
      simp only [hmul, hone, Term.realize_var, Matrix.cons_val_zero] at h
      exact h
    one_mul := fun s ↦ by
      have h := h1 (wkTermMul wkTermOne (Term.var 0)) (Term.var 0)
        (by simp [localBasicAlgEquations]) s
      simp only [hmul, hone, Term.realize_var, Matrix.cons_val_zero] at h
      exact h
    tilde_tilde := fun s ↦ by
      have h := h1 (wkTermTilde (wkTermTilde (Term.var 0))) (Term.var 0)
        (by simp [localBasicAlgEquations]) s
      simpa only [htilde, Term.realize_var, Matrix.cons_val_zero] using h
    tilde_inf := fun s t ↦ by
      have h := h2 (wkTermTilde (wkTermInf (Term.var 0) (Term.var 1)))
        (wkTermSup (wkTermTilde (Term.var 0)) (wkTermTilde (Term.var 1)))
        (by simp [localBasicAlgEquations]) s t
      simp only [htilde, hinf, hsup, Term.realize_var, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h
      exact h }

private lemma structureOfModelsBasic_str_eq {α : Type u} [str : wkRALang.Structure α]
    (hM : ∀ e ∈ localBasicAlgEquations, SatisfiesEquation α e.2.1 e.2.2) :
    @instWkRALangStructure α (structureOfModelsBasic hM) = str := by
  ext n f v
  · cases f with
    | bot =>
      have hv : Fin.elim0 = v := Subsingleton.elim _ _
      rw [← hv]
      rfl
    | top =>
      have hv : Fin.elim0 = v := Subsingleton.elim _ _
      rw [← hv]
      rfl
    | one =>
      have hv : Fin.elim0 = v := Subsingleton.elim _ _
      rw [← hv]
      rfl
    | tilde =>
      have hv : ![v 0] = v := funext fun i ↦ by
        fin_cases i
        rfl
      rw [← hv]
      rfl
    | inf =>
      have hv : ![v 0, v 1] = v := funext fun i ↦ by
        fin_cases i <;> rfl
      rw [← hv]
      rfl
    | sup =>
      have hv : ![v 0, v 1] = v := funext fun i ↦ by
        fin_cases i <;> rfl
      rw [← hv]
      rfl
    | mul =>
      have hv : ![v 0, v 1] = v := funext fun i ↦ by
        fin_cases i <;> rfl
      rw [← hv]
      rfl
  · exact Empty.elim f

private def localCentralCongruence {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (w : A) (hwTop : ⊤ * w = w) (hTopw : w * ⊤ = w)
    (hwInf : w ⊓ ~w = ⊥) (hwSup : w ⊔ ~w = ⊤) : wkRALang.Congruence A where
  r x y := x ⊓ ~w = y ⊓ ~w
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  fun_equiv' {_} f x y hxy := by
    cases f
    · rfl
    · rfl
    · rfl
    · change (~x 0) ⊓ ~w = (~y 0) ⊓ ~w
      have h0 : ~(x 0 ⊓ ~w) = ~(y 0 ⊓ ~w) := congrArg HasTilde.tilde (hxy 0)
      simp only [CyclicInvolutiveUnitalDLatticeMagma.tilde_inf,
        CyclicInvolutiveUnitalDLatticeMagma.tilde_tilde] at h0
      simpa [inf_sup_right, hwInf] using congrArg (· ⊓ ~w) h0
    · change (x 0 ⊓ x 1) ⊓ ~w = (y 0 ⊓ y 1) ⊓ ~w
      calc (x 0 ⊓ x 1) ⊓ ~w = (x 0 ⊓ ~w) ⊓ (x 1 ⊓ ~w) := by ac_rfl
        _ = (y 0 ⊓ ~w) ⊓ (y 1 ⊓ ~w) := by rw [hxy 0, hxy 1]
        _ = (y 0 ⊓ y 1) ⊓ ~w := by ac_rfl
    · change (x 0 ⊔ x 1) ⊓ ~w = (y 0 ⊔ y 1) ⊓ ~w
      simp only [inf_sup_right, hxy 0, hxy 1]
    · change (x 0 * x 1) ⊓ ~w = (y 0 * y 1) ⊓ ~w
      have hdecomp : ∀ z : A, z = (z ⊓ w) ⊔ (z ⊓ ~w) := fun z ↦ by
        rw [← inf_sup_left, hwSup, inf_top_eq]
      have hvanL : ∀ u v : A, (u ⊓ w) * v ⊓ ~w = ⊥ := fun u v ↦ le_bot_iff.mp <|
        (le_inf (inf_le_left.trans
          ((CyclicInvolutiveUnitalDLatticeMagma.mul_le_mul inf_le_right le_top).trans hTopw.le))
          inf_le_right).trans hwInf.le
      have hvanR : ∀ u v : A, u * (v ⊓ w) ⊓ ~w = ⊥ := fun u v ↦ le_bot_iff.mp <|
        (le_inf (inf_le_left.trans
          ((CyclicInvolutiveUnitalDLatticeMagma.mul_le_mul le_top inf_le_right).trans hwTop.le))
          inf_le_right).trans hwInf.le
      have hmul : ∀ u₁ u₂ : A, (u₁ * u₂) ⊓ ~w = ((u₁ ⊓ ~w) * (u₂ ⊓ ~w)) ⊓ ~w := fun u₁ u₂ ↦ by
        conv_lhs => rw [hdecomp u₁, hdecomp u₂]
        rw [CyclicInvolutiveUnitalDLatticeMagma.sup_mul_sup, inf_sup_right, inf_sup_right,
          inf_sup_right, hvanL, hvanL, hvanR, bot_sup_eq, bot_sup_eq, bot_sup_eq]
      rw [hmul (x 0) (x 1), hmul (y 0) (y 1), hxy 0, hxy 1]

private lemma subdirectlyIrreducible_model_general_rep {α : Type u} [str : wkRALang.Structure α]
    (hQ : ∀ e ∈ localDiagWkRAFinEquations, SatisfiesEquation α e.2.1 e.2.2)
    (hSI : IsSubdirectlyIrreducible wkRALang α) :
    ∃ (ι : Type u) (X : ι → Type u) (_ : ∀ i, PartialOrder (X i)),
      (∀ i (x y : X i), x ≤ y ↔ x = y) ∧
      Nonempty (α ↪[wkRALang] ∀ i, WeakeningRel (X i)) := by
  have hbasic : ∀ e ∈ localBasicAlgEquations, SatisfiesEquation α e.2.1 e.2.2 :=
    fun e he ↦ hQ e (Or.inl he)
  let inst : CyclicInvolutiveUnitalDLatticeMagma α := structureOfModelsBasic hbasic
  have hstr : @instWkRALangStructure α inst = str := structureOfModelsBasic_str_eq hbasic
  have hnt : Nontrivial α := hSI.nontrivial
  clear_value inst
  subst hstr
  have heq : ∀ e ∈ localBasicAlgEquations,
      ∀ v : Fin e.1 → α, e.2.1.realize v = e.2.2.realize v :=
    fun e he ↦ satisfiesEquation_iff.mp (hbasic e he)
  have hassoc : ∀ a b c : α, (a * b) * c = a * (b * c) := fun a b c ↦ by
    simpa using heq ⟨3, wkTermMul (wkTermMul (Term.var 0) (Term.var 1)) (Term.var 2),
      wkTermMul (Term.var 0) (wkTermMul (Term.var 1) (Term.var 2))⟩
      (by simp [localBasicAlgEquations]) ![a, b, c]
  have htop_central : ∀ s : α, s ≠ ⊥ → ⊤ * s * ⊤ = ⊤ := by
    intro s hs
    let w := ⊤ * s * ⊤
    have hwInf : w ⊓ ~w = ⊥ := by
      simpa [w] using heq ⟨1, wkTermInf (wkTermMul (wkTermMul wkTermTop (Term.var 0)) wkTermTop)
        (wkTermTilde (wkTermMul (wkTermMul wkTermTop (Term.var 0)) wkTermTop)), wkTermBot⟩
        (by simp [localBasicAlgEquations]) ![s]
    have hwSup : w ⊔ ~w = ⊤ := by
      simpa [w] using heq ⟨1, wkTermSup (wkTermMul (wkTermMul wkTermTop (Term.var 0)) wkTermTop)
        (wkTermTilde (wkTermMul (wkTermMul wkTermTop (Term.var 0)) wkTermTop)), wkTermTop⟩
        (by simp [localBasicAlgEquations]) ![s]
    have hTopU : ⊤ * (~w) * ⊤ = ~w := by
      simpa [w] using heq ⟨1, wkTermMul (wkTermMul wkTermTop
        (wkTermTilde (wkTermMul (wkTermMul wkTermTop (Term.var 0)) wkTermTop))) wkTermTop,
        wkTermTilde (wkTermMul (wkTermMul wkTermTop (Term.var 0)) wkTermTop)⟩
        (by simp [localBasicAlgEquations]) ![s]
    have huTop : ⊤ * (~w) = ~w := by
      calc ⊤ * (~w) = ⊤ * (⊤ * (~w) * ⊤) := by rw [hTopU]
        _ = (⊤ * ⊤) * (~w) * ⊤ := by rw [← hassoc, ← hassoc]
        _ = ⊤ * (~w) * ⊤ := by rw [top_mul_top_eq_top]
        _ = ~w := hTopU
    have hTopu : (~w) * ⊤ = ~w := by
      calc (~w) * ⊤ = (⊤ * (~w) * ⊤) * ⊤ := by rw [hTopU]
        _ = (⊤ * (~w)) * (⊤ * ⊤) := by rw [hassoc]
        _ = ⊤ * (~w) * ⊤ := by rw [top_mul_top_eq_top]
        _ = ~w := hTopU
    let θ₁ := localCentralCongruence w (top_mul_central_eq hassoc s)
      (central_mul_top_eq hassoc s) hwInf hwSup
    let θ₂ := localCentralCongruence (~w) huTop hTopu
      (by rw [CyclicInvolutiveUnitalDLatticeMagma.tilde_tilde, inf_comm]; exact hwInf)
      (by rw [CyclicInvolutiveUnitalDLatticeMagma.tilde_tilde, sup_comm]; exact hwSup)
    have hinf12 : θ₁ ⊓ θ₂ = ⊥ := by
      ext x y
      simp only [Congruence.inf_rel, Congruence.bot_rel]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hxy ↦ hxy ▸ ⟨rfl, rfl⟩⟩
      change x ⊓ ~w = y ⊓ ~w at h1
      change x ⊓ ~(~w) = y ⊓ ~(~w) at h2
      rw [CyclicInvolutiveUnitalDLatticeMagma.tilde_tilde] at h2
      calc x = x ⊓ ⊤ := (inf_top_eq x).symm
        _ = x ⊓ (w ⊔ ~w) := by rw [hwSup]
        _ = (x ⊓ w) ⊔ (x ⊓ ~w) := inf_sup_left x w (~w)
        _ = (y ⊓ w) ⊔ (y ⊓ ~w) := by rw [h1, h2]
        _ = y ⊓ (w ⊔ ~w) := (inf_sup_left y w (~w)).symm
        _ = y ⊓ ⊤ := by rw [hwSup]
        _ = y := inf_top_eq y
    have hor : θ₁ = ⊥ ∨ θ₂ = ⊥ := by
      have hset : sInf ({θ₁, θ₂} : Set (wkRALang.Congruence α)) = ⊥ := by
        rw [sInf_pair]
        exact hinf12
      exact (hSI {θ₁, θ₂} hset).elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm)
    rcases hor with h1 | h2
    · have hw0 : θ₁ w ⊥ := by
        change w ⊓ ~w = ⊥ ⊓ ~w
        rw [hwInf, bot_inf_eq]
      rw [h1, Congruence.bot_rel] at hw0
      exact absurd (le_bot_iff.mp (hw0 ▸ self_le_top_mul_self_mul_top s)) hs
    · have hrel : θ₂ (~w) ⊥ := by
        change (~w) ⊓ ~(~w) = ⊥ ⊓ ~(~w)
        rw [CyclicInvolutiveUnitalDLatticeMagma.tilde_tilde, inf_comm, hwInf, bot_inf_eq]
      rw [h2, Congruence.bot_rel] at hrel
      have htilde_w : w = ⊤ := by
        simpa using congrArg HasTilde.tilde hrel
      exact htilde_w
  have hdiscTerm : IsDiscriminatorTermOn wkRALang α diagDiscriminatorTerm := by
    rw [isDiscriminatorTermOn_iff]
    refine ⟨fun a c ↦ ?_, fun a b c hab ↦ ?_⟩
    · have h0 : algDelta a a = ⊥ := by
        simpa using
          heq ⟨1, termDelta (Term.var 0) (Term.var 0), wkTermBot⟩
            (by simp [localBasicAlgEquations]) ![a]
      simp [h0]
    · have hne : algDelta a b ≠ ⊥ := by
        intro hbot
        apply hab
        have hcomp := heq ⟨2,
          wkTermInf (wkTermTilde (termDelta (Term.var 0) (Term.var 1))) (Term.var 0),
          wkTermInf (wkTermTilde (termDelta (Term.var 0) (Term.var 1))) (Term.var 1)⟩
          (by simp [localBasicAlgEquations]) ![a, b]
        simp only [realize_wkTermInf, realize_wkTermTilde, realize_termDelta, Term.realize_var,
          Matrix.cons_val_zero, Matrix.cons_val_one] at hcomp
        rwa [hbot, CyclicInvolutiveUnitalDLatticeMagma.tilde_bot, top_inf_eq, top_inf_eq] at hcomp
      have htop : algDelta a b = ⊤ := by
        rw [algDelta_def]
        exact htop_central ((algD₁ a b ⊔ algD₂ a b) ⊔ (algD₁ b a ⊔ algD₂ b a))
          (fun h0 ↦ hne (by simp [algDelta_def, h0]))
      simp [htop]
  have hgame : ∀ n : ℕ, ∀ v : Fin (2 + 2 * n) → α, (diagGameRootFormula n).eval α v := by
    intro n v
    rw [← realize_toTerm_eq_top_iff hdiscTerm]
    exact (satisfiesEquation_iff.mp (hQ (localDiagGameFinEquation n) (Or.inr ⟨n, rfl⟩))) v
  let Idx := {p : α × α // p.1 ⊓ p.2 ≠ p.1}
  have hex : ∀ p : Idx, ∃ (X : Type u) (_ : PartialOrder X)
      (h : CyclicInvolutiveUnitalDLatticeMagma.Hom α (WeakeningRel X)),
      (∀ x y : X, x ≤ y ↔ x = y) ∧ h p.1.1 ≠ h p.1.2 := fun p ↦
    exists_discrete_hom_separating hgame p.1.1 p.1.2 p.2
  choose X instPO h hdisc hsep using hex
  refine ⟨Idx, X, instPO, hdisc, ⟨?_⟩⟩
  refine
    { toFun := fun a p ↦ h p a
      inj' := fun a b hab ↦ by
        by_contra hne
        by_cases hle : a ⊓ b = a
        · have hne2 : b ⊓ a ≠ b :=
            fun hle2 ↦ hne (hle.symm.trans ((inf_comm (a := a) (b := b)).trans hle2))
          exact hsep ⟨(b, a), hne2⟩ (congrFun hab ⟨(b, a), hne2⟩).symm
        · exact hsep ⟨(a, b), hle⟩ (congrFun hab ⟨(a, b), hle⟩)
      map_fun' := fun {_} g v ↦ funext fun p ↦ by
        cases g
        · exact (h p).map_bot
        · exact (h p).map_top
        · exact (h p).map_one
        · exact (h p).map_tilde (v 0)
        · exact (h p).map_inf (v 0) (v 1)
        · exact (h p).map_sup (v 0) (v 1)
        · exact (h p).map_mul (v 0) (v 1)
      map_rel' := fun {_} r ↦ Empty.elim r }

/-- The class `representableDiagonalWkRAClass` is an equational variety. -/
theorem isEquationalVariety_representableDiagonalWkRAClass :
    IsEquationalVariety representableDiagonalWkRAClass.{u} := by
  refine ⟨localDiagWkRAFinEquations, Set.Subset.antisymm ?_ ?_⟩
  · rintro ⟨α, str⟩ hM eEq heEq
    rw [mem_representableDiagonalWkRAClass_iff] at hM
    obtain ⟨inst, hstr, _, hgen⟩ := hM
    rw [isGeneralDiagonalRepresentable_def] at hgen
    obtain ⟨ι, X, instPO, hdisc, ⟨e⟩⟩ := hgen
    dsimp only at inst hstr e
    subst hstr
    exact e.satisfiesEquation (SatisfiesEquation.pi fun i ↦
      weakeningRel_satisfies_localDiagWkRAFinEquations (hdisc i) eEq heEq)
  · rintro ⟨α, str⟩ hM
    have hbasic : ∀ e ∈ localBasicAlgEquations, SatisfiesEquation α e.2.1 e.2.2 :=
      fun e he ↦ hM e (Or.inl he)
    let inst : CyclicInvolutiveUnitalDLatticeMagma α := structureOfModelsBasic hbasic
    have hstr : @instWkRALangStructure α inst = str := structureOfModelsBasic_str_eq hbasic
    rw [mem_representableDiagonalWkRAClass_iff]
    refine ⟨inst, hstr, ?_, ?_⟩
    · intro a b c
      have h := (satisfiesEquation_iff.mp (hbasic
        ⟨3, wkTermMul (wkTermMul (Term.var 0) (Term.var 1)) (Term.var 2),
          wkTermMul (Term.var 0) (wkTermMul (Term.var 1) (Term.var 2))⟩
        (by simp [localBasicAlgEquations]))) ![a, b, c]
      clear_value inst
      subst hstr
      simpa using h
    · clear_value inst
      subst hstr
      rw [isGeneralDiagonalRepresentable_def]
      let eBirk := birkhoffSubdirectEmbedding wkRALang α
      have hfactor : ∀ i : BirkhoffIdx wkRALang α,
          ∃ (κ : Type u) (X : κ → Type u) (_ : ∀ k, PartialOrder (X k)),
            (∀ k (x y : X k), x ≤ y ↔ x = y) ∧
            Nonempty (i.1.Quotient ↪[wkRALang] ∀ k, WeakeningRel (X k)) := fun i ↦
        subdirectlyIrreducible_model_general_rep
          (fun e he ↦ satisfiesEquation_iff.mpr
            (birkhoffQuotient_realize_term_eq_of_forall (satisfiesEquation_iff.mp (hM e he)) i))
          (isSubdirectlyIrreducible_birkhoffQuotient i)
      choose κ X instPO hdisc hemb using hfactor
      let embI : ∀ i : BirkhoffIdx wkRALang α,
          i.1.Quotient ↪[wkRALang] ∀ k : κ i, WeakeningRel (X i k) :=
        fun i ↦ Classical.choice (hemb i)
      refine ⟨Σ i : BirkhoffIdx wkRALang α, κ i, fun p ↦ X p.1 p.2, fun p ↦ instPO p.1 p.2,
        fun p ↦ hdisc p.1 p.2, ⟨?_⟩⟩
      exact
        { toFun := fun a p ↦ embI p.1 (eBirk a p.1) p.2
          inj' := fun a b hab ↦ eBirk.injective (funext fun i ↦ (embI i).injective
            (funext fun k ↦ congrFun hab ⟨i, k⟩))
          map_fun' := fun {_} g v ↦ funext fun p ↦ by
            have h1 := congrFun ((embI p.1).map_fun g (fun j ↦ eBirk (v j) p.1)) p.2
            have h2 : eBirk (Structure.funMap g v) p.1 =
                Structure.funMap g (fun j ↦ eBirk (v j) p.1) :=
              congrFun (eBirk.map_fun g v) p.1
            rw [h2]
            exact h1
          map_rel' := fun {_} r ↦ Empty.elim r }

/-- **Corollary 2**: Representable diagonal weakening relation algebras form a discriminator
variety. -/
theorem isDiscriminatorVariety_representableDiagonalWkRAClass :
    IsDiscriminatorVariety representableDiagonalWkRAClass.{u} :=
  ⟨isEquationalVariety_representableDiagonalWkRAClass, diagDiscriminatorTerm,
    fun _ hM hSI ↦
      isDiscriminatorTermOn_of_mem_representableDiagonalWkRAClass_of_isSubdirectlyIrreducible
        hM hSI⟩

/-- Non-vacuity witness for **Corollary 2**: the two-element algebra `WeakeningRel PUnit.{u + 1}`
is nontrivial, diagonally representable, and belongs to `representableDiagonalWkRAClass.{u}`. -/
theorem weakeningRel_punit_mem_representableDiagonalWkRAClass :
    Nontrivial (WeakeningRel PUnit.{u + 1}) ∧
      IsRepresentableDiagonal (WeakeningRel PUnit.{u + 1}) ∧
      CategoryTheory.Bundled.of (c := wkRALang.Structure) (WeakeningRel PUnit.{u + 1}) ∈
        representableDiagonalWkRAClass.{u} := by
  have hNontriv : Nontrivial (WeakeningRel PUnit.{u + 1}) :=
    ⟨⟨⊥, ⊤, fun h ↦ (WeakeningRel.mem_bot (PUnit.unit, PUnit.unit)).mp (h ▸ trivial)⟩⟩
  have hRep : IsRepresentableDiagonal (WeakeningRel PUnit.{u + 1}) :=
    (isRepresentableDiagonal_def (WeakeningRel PUnit.{u + 1})).mpr
      ⟨PUnit.{u + 1}, inferInstance, CyclicInvolutiveUnitalDLatticeMagma.Hom.id,
        ⟨Function.injective_id, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩,
        fun _ _ ↦ ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ le_rfl⟩⟩
  refine ⟨hNontriv, hRep, (mem_representableDiagonalWkRAClass_iff).mpr ?_⟩
  exact ⟨WeakeningRel.instCyclicInvolutiveUnitalDLatticeMagma, rfl, WeakeningRel.mul_assoc,
    hRep.isGeneralDiagonalRepresentable⟩

end

end Papers.arxiv_2301_02213
