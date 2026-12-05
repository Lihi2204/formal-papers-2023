module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreea-Teodora Nász, "Solving the Weighted
   HOM-Problem With the Help of Unambiguity", arXiv:2309.02761,
   https://arxiv.org/abs/2309.02761, DOI: https://doi.org/10.4204/EPTCS.386.16. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02761.Examples

/-!
# Counterexample to Literal Automaton Equality in Lemma `lm:linB-Blin` Over `ℤ`

In Lemma `lm:linB-Blin` (`main.tex:766-772`), Nász states that for an unambiguous eq-restricted
`WTAh` `A` over an arbitrary commutative semiring `S` and height bound `h`,
`lin(A, h)^𝔹 = linearize(A^𝔹, h)`. While both sides always recognize the exact same tree language
(`WTAh.language_toTAHom_linearize_eq_language_linearize_booleanize`, which is all that Theorem
`thm:regularity` requires), literal equality of the rule sets can fail over a non-zero-sum-free
ring such as `ℤ` at a non-co-accessible state whose distinct runs cancel to zero weight
(`1 + (-1) = 0`).

This module provides a self-contained compiling witness `linB_ne_Blin_int_counterexample` over `ℤ`
(with `A` eq-restricted, unambiguous, zero-divisor-avoiding, and having nonempty support), paired
with the two sharp repairs proved in `Linearization.lean` (adding either zero-sum freeness
`[Subsingleton (AddUnits S)]` or co-accessibility/trimness of `A`).

## Main results

* `Papers.arxiv_2309_02761.linB_ne_Blin_int_counterexample`

## References

* A.-T. Nász, *Solving the Weighted HOM-Problem With the Help of Unambiguity*, EPTCS 386 (2023),
  Lemma `lm:linB-Blin` (`main.tex:766-772`), `arXiv:2309.02761`.
-/

namespace Papers.arxiv_2309_02761

public section

private abbrev leafC {Γ : Type*} {rk : Γ → ℕ} {Z : Type*} (σ : Γ) (h : rk σ = 0) :
    RankedTree rk Z :=
  RankedTree.node σ fun i ↦ Fin.elim0 (h ▸ i)

private abbrev unaryC {Γ : Type*} {rk : Γ → ℕ} {Z : Type*} (σ : Γ) (t : RankedTree rk Z) :
    RankedTree rk Z :=
  RankedTree.node σ fun _ ↦ t

private abbrev binaryC {Γ : Type*} {rk : Γ → ℕ} {Z : Type*} (σ : Γ)
    (t₁ t₂ : RankedTree rk Z) : RankedTree rk Z :=
  RankedTree.node σ fun i ↦ if i.val = 0 then t₁ else t₂

private theorem posVar_mkWTA_zeroC {Γ : Type*} {rk : Γ → ℕ} {Q : Type*}
    {σ : Γ} (h : rk σ = 0) (f : Fin (rk σ) → Q) (q : Q) :
    (Rule.mkWTA σ f q).lhs.posVar = ∅ := by
  ext p
  simp only [Rule.mkWTA_lhs, RankedTree.posVar_node, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_exists]
  intro i; exact Fin.elim0 (h ▸ i)

private theorem posVar_mkWTA_oneC {Γ : Type*} {rk : Γ → ℕ} {Q : Type*}
    {σ : Γ} (h : rk σ = 1) (q₀ q : Q) :
    (Rule.mkWTA (rk := rk) σ (fun _ ↦ q₀) q).lhs.posVar = {[0]} := by
  ext p
  simp only [Rule.mkWTA_lhs, RankedTree.posVar_node, RankedTree.posVar_var,
    Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨i, _, rfl, rfl⟩
    have hi : i.val = 0 := by have := i.isLt; omega
    simp [hi]
  · rintro rfl
    exact ⟨⟨0, by omega⟩, [], rfl, rfl⟩

private theorem isValidRun_mk_zeroC {Γ : Type*} {rk : Γ → ℕ} {Q : Type*}
    {R : Finset (Rule rk Q)} {r : Rule rk Q}
    (hr : r ∈ R) (hpos : r.lhs.posVar = ∅)
    (sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q) :
    PreRun.IsValidRun R (PreRun.mk r sub) := by
  rw [PreRun.isValidRun_mk]
  exact ⟨hr, fun _ hp ↦ False.elim (Finset.notMem_empty _ (hpos ▸ hp)),
    fun _ hp ↦ False.elim (Finset.notMem_empty _ (hpos ▸ hp)),
    fun _ hp ↦ False.elim (Finset.notMem_empty _ (hpos ▸ hp))⟩

private theorem yield_mk_zeroC {Γ : Type*} {rk : Γ → ℕ} {Q : Type*}
    (r : Rule rk Q) (σ : Γ) (h : rk σ = 0)
    (hlhs : r.lhs = RankedTree.node σ fun i ↦ RankedTree.var (Fin.elim0 (h ▸ i)))
    (sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q) :
    (PreRun.mk r sub).yield = leafC σ h := by
  rw [yield_mk_of_lhs_wta hlhs]
  congr 1; funext i; exact Fin.elim0 (h ▸ i)

private theorem yield_mk_unaryC {Γ : Type*} {rk : Γ → ℕ} {Q : Type*}
    (r : Rule rk Q) (σ : Γ) (q₀ : Q) (h : rk σ = 1)
    (hlhs : r.lhs = RankedTree.node σ fun _ ↦ RankedTree.var q₀)
    (sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q) (hp0 : [0] ∈ r.lhs.posVar) :
    (PreRun.mk r sub).yield = unaryC σ (sub [0] hp0).yield := by
  rw [yield_mk_of_lhs_wta hlhs]
  congr 1; funext i
  have hfn : ∀ (p q : Pos) (hp : p ∈ r.lhs.posVar) (hq : q ∈ r.lhs.posVar),
      p = q → sub p hp = sub q hq := by
    rintro p _ hp hq rfl; rfl
  exact congrArg PreRun.yield (hfn [i.val] [0] _ hp0 (by congr 1; have := i.isLt; omega))

private theorem substAtVarsDep_eq_of_eq_empty {Γ : Type*} {rk : Γ → ℕ} {Z : Type*}
    {t₁ t₂ : RankedTree rk Z} (heq : t₁ = t₂) (h₁ : t₁.posVar = ∅)
    (f₁ : (p : Pos) → p ∈ t₁.posVar → GroundTree rk)
    (f₂ : (p : Pos) → p ∈ t₂.posVar → GroundTree rk) :
    t₁.substAtVarsDep f₁ = t₂.substAtVarsDep f₂ := by
  subst heq
  exact RankedTree.substAtVarsDep_congr fun _ hp ↦ False.elim (Finset.notMem_empty _ (h₁ ▸ hp))

/-- Counterexample demonstrating that literal automaton equality
`lin(A, h)^𝔹 = linearize(A^𝔹, h)` in Lemma `lm:linB-Blin` (`main.tex:766-772`) fails over the
non-zero-sum-free commutative ring `ℤ` at a non-co-accessible state whose distinct runs cancel to
zero weight (`1 + (-1) = 0`), even when `A` is eq-restricted, unambiguous, avoids zero-divisors,
and has nonempty support. -/
theorem linB_ne_Blin_int_counterexample :
    ∃ (A : WTAh ℤ rkDeltaHom (Fin 5)) (hEqR : A.IsEqRestricted 4),
      A.AvoidsZeroDivisors ∧ A.IsUnambiguous ∧
      A.series (RankedTree.node DeltaHom.a Fin.elim0) ≠ 0 ∧
      (A.linearize 4 hEqR 1).toTAHom (A.isWTG_linearize 4 hEqR 1) ≠
        (A.booleanize 4 hEqR).linearize 1 := by
  let rAf : Rule rkDeltaHom (Fin 5) := Rule.mkWTA .a (fun i ↦ Fin.elim0 i) 3
  let rA1 : Rule rkDeltaHom (Fin 5) := Rule.mkWTA .a (fun i ↦ Fin.elim0 i) 0
  let rA2 : Rule rkDeltaHom (Fin 5) := Rule.mkWTA .a (fun i ↦ Fin.elim0 i) 1
  let rG1 : Rule rkDeltaHom (Fin 5) := Rule.mkWTA .g (fun _ ↦ 0) 2
  let rG2 : Rule rkDeltaHom (Fin 5) := Rule.mkWTA .g (fun _ ↦ 1) 2
  let rBotA : Rule rkDeltaHom (Fin 5) := Rule.mkWTA .a (fun _ ↦ 4) 4
  let rBotG : Rule rkDeltaHom (Fin 5) := Rule.mkWTA .g (fun _ ↦ 4) 4
  let rBotK : Rule rkDeltaHom (Fin 5) := Rule.mkWTA .k (fun _ ↦ 4) 4
  have hpAf : rAf.lhs.posVar = ∅ := posVar_mkWTA_zeroC rfl (fun i ↦ Fin.elim0 i) 3
  have hpA1 : rA1.lhs.posVar = ∅ := posVar_mkWTA_zeroC rfl (fun i ↦ Fin.elim0 i) 0
  have hpA2 : rA2.lhs.posVar = ∅ := posVar_mkWTA_zeroC rfl (fun i ↦ Fin.elim0 i) 1
  have hpG1 : rG1.lhs.posVar = {[0]} := posVar_mkWTA_oneC rfl 0 2
  have hpG2 : rG2.lhs.posVar = {[0]} := posVar_mkWTA_oneC rfl 1 2
  let lhsBad : RankedTree rkDeltaHom (Fin 5) := binaryC .k (.var 2) (.var 4)
  have hposBad : lhsBad.posVar = {[0], [1]} := by
    ext p
    simp only [lhsBad, binaryC, RankedTree.posVar_node, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro ⟨⟨n, hn⟩, q, hq, rfl⟩
      rcases n with _ | _ | n
      · simp only [↓reduceIte, RankedTree.posVar_var, Finset.mem_singleton] at hq
        subst hq; exact Or.inl rfl
      · simp only [Nat.add_one_ne_zero, ↓reduceIte, RankedTree.posVar_var,
          Finset.mem_singleton] at hq
        subst hq; exact Or.inr rfl
      · have h2 : rkDeltaHom DeltaHom.k = 2 := rfl; rw [h2] at hn; omega
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by decide⟩, [], by simp, rfl⟩
      · exact ⟨⟨1, by decide⟩, [], by simp, rfl⟩
  let rBad : Rule rkDeltaHom (Fin 5) :=
    { lhs := lhsBad
      lhs_not_var := rfl
      equiv := {([0], [0]), ([0], [1]), ([1], [0]), ([1], [1])}
      equiv_mem := fun pair hp ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rw [hposBad]; rcases hp with rfl | rfl | rfl | rfl <;> simp
      equiv_refl := fun p hp ↦ by
        rw [hposBad] at hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
        rcases hp with rfl | rfl <;> simp
      equiv_symm := fun p₁ p₂ hp ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp ⊢
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      equiv_trans := fun p₁ p₂ p₃ h1 h2 ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2 ⊢
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases h2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            decide
      target := 2 }
  let A : WTAh ℤ rkDeltaHom (Fin 5) :=
    { final := {3}
      rules := {rAf, rA1, rA2, rG1, rG2, rBad, rBotA, rBotG, rBotK}
      wt := fun r ↦ if r = rG2 then -1 else 1 }
  have hmemA : ∀ r, r ∈ A.rules ↔
      r = rAf ∨ r = rA1 ∨ r = rA2 ∨ r = rG1 ∨ r = rG2 ∨ r = rBad ∨
      r = rBotA ∨ r = rBotG ∨ r = rBotK := fun r ↦ by
    dsimp only [A]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  have hEqR : A.IsEqRestricted 4 := by
    refine ⟨by simp [A], fun σ ↦ ?_, fun σ ↦ ?_, fun r hr htg ↦ ?_, fun r hr hne p hp ↦ ?_⟩
    · cases σ with
      | a =>
        exact (hmemA _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      | g =>
        exact (hmemA _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      | k =>
        exact (hmemA _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
    · dsimp only [A]; split_ifs with h
      · exact False.elim (by
          have := congrArg Rule.target h
          simp [rG2, Rule.mkWTA_target] at this)
      · rfl
    · rw [hmemA] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [rAf, Rule.mkWTA_target] at htg
      · simp [rA1, Rule.mkWTA_target] at htg
      · simp [rA2, Rule.mkWTA_target] at htg
      · simp [rG1, Rule.mkWTA_target] at htg
      · simp [rG2, Rule.mkWTA_target] at htg
      · simp [rBad] at htg
      · exact ⟨.a, rfl⟩
      · exact ⟨.g, rfl⟩
      · exact ⟨.k, rfl⟩
    · rw [hmemA] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (Finset.notMem_empty _ (hpAf ▸ hp))
      · exact False.elim (Finset.notMem_empty _ (hpA1 ▸ hp))
      · exact False.elim (Finset.notMem_empty _ (hpA2 ▸ hp))
      · rw [hpG1, Finset.mem_singleton] at hp; subst hp
        refine ⟨[0], ⟨(rG1.mem_equivClass_iff [0] [0]).mpr
            ⟨by rw [hpG1]; exact Finset.mem_singleton_self _,
              rG1.equiv_refl [0] (by rw [hpG1]; exact Finset.mem_singleton_self _)⟩,
          by decide⟩, fun q ⟨hq, _⟩ ↦ ?_⟩
        have hqm := ((rG1.mem_equivClass_iff [0] q).mp hq).1
        rw [hpG1, Finset.mem_singleton] at hqm; exact hqm
      · rw [hpG2, Finset.mem_singleton] at hp; subst hp
        refine ⟨[0], ⟨(rG2.mem_equivClass_iff [0] [0]).mpr
            ⟨by rw [hpG2]; exact Finset.mem_singleton_self _,
              rG2.equiv_refl [0] (by rw [hpG2]; exact Finset.mem_singleton_self _)⟩,
          by decide⟩, fun q ⟨hq, _⟩ ↦ ?_⟩
        have hqm := ((rG2.mem_equivClass_iff [0] q).mp hq).1
        rw [hpG2, Finset.mem_singleton] at hqm; exact hqm
      · refine ⟨[0], ⟨?_, by change some (2 : Fin 5) ≠ some 4; decide⟩, fun q ⟨hq_cls, hq_ne⟩ ↦ ?_⟩
        · rw [Rule.mem_equivClass_iff]; rw [hposBad] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          refine ⟨by rw [hposBad]; simp, ?_⟩
          rcases hp with rfl | rfl <;> simp [rBad]
        · have hqm := ((rBad.mem_equivClass_iff p q).mp hq_cls).1
          rw [hposBad] at hqm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
          rcases hqm with rfl | rfl
          · rfl
          · exact (hq_ne rfl).elim
      · exact (hne rfl).elim
      · exact (hne rfl).elim
      · exact (hne rfl).elim
  have hzd : A.AvoidsZeroDivisors :=
    WTAh.avoidsZeroDivisors_of_noZeroDivisors fun _ _ ↦ by dsimp only [A]; split_ifs <;> omega
  have hacc_only : ∀ ρ : PreRun rkDeltaHom (Fin 5), A.IsAcceptingRun ρ →
      ρ = PreRun.mk rAf fun _ hp ↦ False.elim (Finset.notMem_empty _ (hpAf ▸ hp)) := by
    intro ρ hacc
    obtain ⟨hval, _, hfin⟩ := (WTAh.isAcceptingRun_iff A ρ).mp hacc
    cases ρ with
    | mk r sub =>
      have hmk := (PreRun.isValidRun_mk A.rules r sub).mp hval
      have htg : r.target = 3 := Finset.mem_singleton.mp hfin
      have hr : r = rAf := by
        have hrm := (hmemA r).mp hmk.1
        rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · simp [rA1, Rule.mkWTA_target] at htg
        · simp [rA2, Rule.mkWTA_target] at htg
        · simp [rG1, Rule.mkWTA_target] at htg
        · simp [rG2, Rule.mkWTA_target] at htg
        · simp [rBad] at htg
        · simp [rBotA, Rule.mkWTA_target] at htg
        · simp [rBotG, Rule.mkWTA_target] at htg
        · simp [rBotK, Rule.mkWTA_target] at htg
      subst hr
      exact PreRun.mk_eq_of_eq rfl fun _ hp _ ↦ False.elim (Finset.notMem_empty _ (hpAf ▸ hp))
  have hunamb : A.IsUnambiguous := by
    rw [WTAh.isUnambiguous_iff]
    intro _ ρ₁ ρ₂ h₁ h₂ _ _
    exact (hacc_only ρ₁ h₁).trans (hacc_only ρ₂ h₂).symm
  have hser_a : A.series (RankedTree.node DeltaHom.a Fin.elim0) ≠ 0 := by
    let ρf : PreRun rkDeltaHom (Fin 5) :=
      PreRun.mk rAf fun _ hp ↦ False.elim (Finset.notMem_empty _ (hpAf ▸ hp))
    have hvf : PreRun.IsValidRun A.rules ρf :=
      isValidRun_mk_zeroC ((hmemA _).mpr (Or.inl rfl)) hpAf _
    have hyf : ρf.yield = RankedTree.node DeltaHom.a Fin.elim0 := yield_mk_zeroC rAf .a rfl rfl _
    have haccf : A.IsAcceptingRun ρf := (WTAh.isAcceptingRun_iff A ρf).mpr
      ⟨hvf, (WTAh.avoidsZeroDivisors_iff A).mp hzd ρf hvf, Finset.mem_singleton_self 3⟩
    have hsing : A.acceptingRuns (RankedTree.node DeltaHom.a Fin.elim0) = {ρf} := by
      ext ρ; rw [Finset.mem_singleton]
      exact ⟨fun h ↦ hacc_only ρ ((WTAh.mem_acceptingRuns A _ ρ).mp h).1,
        fun h ↦ h ▸ (WTAh.mem_acceptingRuns A _ ρf).mpr ⟨haccf, hyf⟩⟩
    rw [WTAh.series_eq_sum_acceptingRuns, hsing, Finset.sum_singleton]
    exact (WTAh.avoidsZeroDivisors_iff A).mp hzd ρf hvf
  refine ⟨A, hEqR, hzd, hunamb, hser_a, fun hEq ↦ ?_⟩
  have hrules_eq := congrArg TAHom.rules hEq
  rw [WTAh.toTAHom_rules] at hrules_eq
  let ga : GroundTree rkDeltaHom := unaryC .g (leafC .a rfl)
  have hga_ht : ga.height ≤ 1 := by
    dsimp only [ga, unaryC]; rw [RankedTree.height_node]
    have h0 : (leafC (rk := rkDeltaHom) (Z := Empty) .a rfl).height = 0 := by
      dsimp only [leafC]; rw [RankedTree.height_node]; rfl
    exact Finset.sup_le fun _ _ ↦ by rw [h0]
  have hne_bad : rBad.target ≠ 4 := by change (2 : Fin 5) ≠ 4; decide
  have hrBad_mem : rBad ∈ A.rules :=
    (hmemA _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  let rBadB := WTAh.booleanizeRule 4 rBad hne_bad
  have hrBadB_mem : rBadB ∈ (A.booleanize 4 hEqR).rules :=
    (WTAh.mem_booleanize_rules_iff A 4 hEqR rBadB).mpr ⟨rBad, hrBad_mem, hne_bad, rfl⟩
  let fB : (p : Pos) → p ∈ rBadB.constrainedPos → GroundTree rkDeltaHom := fun _ _ ↦ ga
  have hfB_adm : fB ∈ TAHom.linAdmissible (A.booleanize 4 hEqR) 1 rBadB := by
    rw [TAHom.mem_linAdmissible_iff]
    refine ⟨fun _ _ ↦ hga_ht, fun _ _ _ _ _ ↦ rfl, fun p hp ↦ ?_⟩
    have hp_v : p ∈ rBad.lhs.posVar := by
      have := rBadB.constrainedPos_subset_posVar hp
      rwa [WTAh.booleanizeRule_lhs_posVar] at this
    have hp₀_cls : [0] ∈ rBad.equivClass p := by
      rw [Rule.mem_equivClass_iff, hposBad]
      rw [hposBad] at hp_v
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp_v
      refine ⟨Finset.mem_insert_self _ _, ?_⟩
      rcases hp_v with rfl | rfl <;> simp [rBad]
    have hvarB : rBadB.lhs.varAt p = some ⟨2, by decide⟩ :=
      WTAh.booleanizeRule_lhs_varAt hEqR hrBad_mem hne_bad hp_v hp₀_cls (by decide) rfl
    rw [hvarB]
    dsimp only [fB]
    rw [WTAh.stateLanguage_booleanize]
    let ρA1 : PreRun rkDeltaHom (Fin 5) :=
      PreRun.mk rA1 fun _ hp' ↦ False.elim (Finset.notMem_empty _ (hpA1 ▸ hp'))
    let ρG1 : PreRun rkDeltaHom (Fin 5) := PreRun.mk rG1 fun _ _ ↦ ρA1
    refine ⟨ρG1, ?_, ?_, rfl⟩
    · rw [PreRun.isValidRun_mk]
      refine ⟨(hmemA _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
        fun q hq ↦ ?_, fun _ _ _ _ _ ↦ rfl, fun _ _ ↦
        isValidRun_mk_zeroC ((hmemA _).mpr (Or.inr (Or.inl rfl))) hpA1 _⟩
      rw [hpG1, Finset.mem_singleton] at hq; subst hq; rfl
    · dsimp only [ρG1, ga]
      rw [yield_mk_unaryC rG1 .g 0 rfl rfl _ (by rw [hpG1]; exact Finset.mem_singleton_self _),
        yield_mk_zeroC rA1 .a rfl rfl]
  let rInst := TAHom.linRule rBadB fB
  have hrInst_in_B : rInst ∈ ((A.booleanize 4 hEqR).linearize 1).rules :=
    (TAHom.mem_linearize_rules_iff _ 1 _).mpr ⟨rBadB, hrBadB_mem, fB, hfB_adm, rfl⟩
  rw [← hrules_eq, WTAh.mem_linearize_rules_iff] at hrInst_in_B
  obtain ⟨r, hr, hr_ne, f, hf_adm, hr_eq⟩ := hrInst_in_B
  have hcon0 : [0] ∈ rBad.constrainedPos :=
    (Rule.mem_constrainedPos_iff rBad [0]).mpr ⟨by rw [hposBad]; simp, [1], by rw [hposBad]; simp,
      by decide, by simp [rBad]⟩
  have hcon1 : [1] ∈ rBad.constrainedPos :=
    (Rule.mem_constrainedPos_iff rBad [1]).mpr ⟨by rw [hposBad]; simp, [0], by rw [hposBad]; simp,
      by decide, by simp [rBad]⟩
  have hpos_rInst : rInst.lhs.posVar = ∅ := by
    dsimp only [rInst]
    rw [TAHom.linRule_lhs_posVar, WTAh.booleanizeRule_lhs_posVar,
      WTAh.constrainedPos_booleanizeRule, hposBad]
    ext p
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and, not_not]
    rintro (rfl | rfl)
    · exact hcon0
    · exact hcon1
  have hr_is_bad : r = rBad := by
    have htg := congrArg (fun x : Rule rkDeltaHom { q : Fin 5 // q ≠ 4 } ↦ x.target.1) hr_eq
    rw [WTAh.linRule_target] at htg
    dsimp only [rInst] at htg
    rw [TAHom.linRule_target, WTAh.booleanizeRule_target] at htg
    have hpv := congrArg (fun x : Rule rkDeltaHom { q : Fin 5 // q ≠ 4 } ↦ x.lhs.posVar) hr_eq
    rw [WTAh.linRule_lhs_posVar, hpos_rInst] at hpv
    rw [hmemA] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [rAf, rBad, Rule.mkWTA_target] at htg
    · simp [rA1, rBad, Rule.mkWTA_target] at htg
    · simp [rA2, rBad, Rule.mkWTA_target] at htg
    · exfalso
      have h0 : [0] ∈ rG1.lhs.posVar.filter (· ∉ rG1.constrainedPos) := by
        rw [Finset.mem_filter, hpG1, Finset.mem_singleton]
        refine ⟨rfl, fun hc ↦ ?_⟩
        obtain ⟨_, p', _, hne, hrel⟩ := (Rule.mem_constrainedPos_iff rG1 [0]).mp hc
        exact hne ((Rule.isLinear_iff rG1).mp (Rule.isLinear_mkLinear _ _ _) ([0], p') hrel).symm
      rw [hpv] at h0; exact Finset.notMem_empty _ h0
    · exfalso
      have h0 : [0] ∈ rG2.lhs.posVar.filter (· ∉ rG2.constrainedPos) := by
        rw [Finset.mem_filter, hpG2, Finset.mem_singleton]
        refine ⟨rfl, fun hc ↦ ?_⟩
        obtain ⟨_, p', _, hne, hrel⟩ := (Rule.mem_constrainedPos_iff rG2 [0]).mp hc
        exact hne ((Rule.isLinear_iff rG2).mp (Rule.isLinear_mkLinear _ _ _) ([0], p') hrel).symm
      rw [hpv] at h0; exact Finset.notMem_empty _ h0
    · rfl
    · exact (hr_ne rfl).elim
    · exact (hr_ne rfl).elim
    · exact (hr_ne rfl).elim
  subst hr_is_bad
  have hf0_eq : f [0] hcon0 = ga := by
    rw [WTAh.linRule_eq_taHom_linRule_booleanizeRule] at hr_eq
    have hposL : (TAHom.linRule rBadB
        (fun p hp ↦ f p (by rwa [WTAh.constrainedPos_booleanizeRule] at hp))).lhs.posVar = ∅ := by
      have hr_eq' : TAHom.linRule rBadB
          (fun p hp ↦ f p (by rwa [WTAh.constrainedPos_booleanizeRule] at hp)) = rInst := hr_eq
      rw [hr_eq']; exact hpos_rInst
    let f_uL : (p : Pos) → p ∈ (TAHom.linRule rBadB
        (fun p hp ↦ f p (by rwa [WTAh.constrainedPos_booleanizeRule] at hp))).lhs.posVar →
        GroundTree rkDeltaHom := fun _ hp ↦ False.elim (Finset.notMem_empty _ (hposL ▸ hp))
    let f_uR : (p : Pos) → p ∈ rInst.lhs.posVar → GroundTree rkDeltaHom :=
      fun _ hp ↦ False.elim (Finset.notMem_empty _ (hpos_rInst ▸ hp))
    have hc_all : ∀ p, p ∈ rBadB.lhs.posVar → p ∈ rBadB.constrainedPos := by
      intro p hp
      rw [WTAh.booleanizeRule_lhs_posVar, hposBad] at hp
      rw [WTAh.constrainedPos_booleanizeRule]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact hcon0
      · exact hcon1
    have hL := TAHom.yield_linRule_eq rBadB
      (fun p hp ↦ f p (by rwa [WTAh.constrainedPos_booleanizeRule] at hp))
      f_uL (fun p hp ↦ f p (by
        have hc := hc_all p hp; rwa [WTAh.constrainedPos_booleanizeRule] at hc))
      (fun _ _ _ ↦ rfl) (fun p hp _ hnc ↦ (hnc (hc_all p hp)).elim)
    have hR := TAHom.yield_linRule_eq rBadB fB
      f_uR (fun _ _ ↦ ga) (fun _ _ _ ↦ rfl) (fun p hp _ hnc ↦ (hnc (hc_all p hp)).elim)
    have hLR := substAtVarsDep_eq_of_eq_empty (congrArg Rule.lhs hr_eq) hposL f_uL f_uR
    have heq_y := hL.symm.trans (hLR.trans hR)
    have hp0_B : [0] ∈ rBadB.lhs.posVar := by
      rw [WTAh.booleanizeRule_lhs_posVar, hposBad]; simp
    have hsub := congrArg (fun t : GroundTree rkDeltaHom ↦ t.subtree [0]) heq_y
    rw [RankedTree.subtree_substAtVarsDep_of_mem_posVar hp0_B,
      RankedTree.subtree_substAtVarsDep_of_mem_posVar hp0_B] at hsub
    exact Option.some.inj hsub
  have hwt_ne := ((WTAh.mem_linAdmissible_iff A 1 rBad f).mp hf_adm).2.2 [0] hcon0
  have hvar0 : rBad.lhs.varAt [0] = some 2 := rfl
  rw [hvar0] at hwt_ne
  dsimp only at hwt_ne
  rw [hf0_eq] at hwt_ne
  have hwt_zero : A.wtState 2 ga = 0 := by
    rw [WTAh.wtState_eq_sum]
    let ρA1 : PreRun rkDeltaHom (Fin 5) :=
      PreRun.mk rA1 fun _ hp' ↦ False.elim (Finset.notMem_empty _ (hpA1 ▸ hp'))
    let ρA2 : PreRun rkDeltaHom (Fin 5) :=
      PreRun.mk rA2 fun _ hp' ↦ False.elim (Finset.notMem_empty _ (hpA2 ▸ hp'))
    let ρ1 : PreRun rkDeltaHom (Fin 5) := PreRun.mk rG1 fun _ _ ↦ ρA1
    let ρ2 : PreRun rkDeltaHom (Fin 5) := PreRun.mk rG2 fun _ _ ↦ ρA2
    have hruns : PreRun.runsFor A.rules ga 2 = {ρ1, ρ2} := by
      ext ρ
      rw [PreRun.mem_runsFor, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hy, htg⟩
        cases ρ with
        | mk r' sub' =>
          rw [PreRun.target_mk] at htg
          have hmk' := (PreRun.isValidRun_mk A.rules r' sub').mp hv
          have hr' := (hmemA r').mp hmk'.1
          rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp [rAf, Rule.mkWTA_target] at htg
          · simp [rA1, Rule.mkWTA_target] at htg
          · simp [rA2, Rule.mkWTA_target] at htg
          · left
            refine PreRun.mk_eq_of_eq rfl fun p hp _ ↦ ?_
            rw [hpG1, Finset.mem_singleton] at hp; subst hp
            cases hsub : sub' [0] (by rw [hpG1]; exact Finset.mem_singleton_self _) with
            | mk rc subc =>
              have hmkc := (PreRun.isValidRun_mk A.rules rc subc).mp
                (hsub ▸ hmk'.2.2.2 [0] (by rw [hpG1]; exact Finset.mem_singleton_self _))
              have htgc : rc.target = 0 :=
                (by simpa [rG1, Rule.mkWTA_lhs, hsub] using
                  (hmk'.2.1 [0] (by rw [hpG1]; exact Finset.mem_singleton_self _)).symm :
                  0 < rkDeltaHom DeltaHom.g ∧ rc.target = 0).2
              have hrc : rc = rA1 := by
                rcases (hmemA rc).mp hmkc.1 with
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  first | rfl | (simp [rAf, rA2, rG1, rG2, rBad, rBotA, rBotG, rBotK,
                    Rule.mkWTA_target] at htgc)
              subst hrc
              exact PreRun.mk_eq_of_eq rfl fun _ hp' _ ↦
                False.elim (Finset.notMem_empty _ (hpA1 ▸ hp'))
          · right
            refine PreRun.mk_eq_of_eq rfl fun p hp _ ↦ ?_
            rw [hpG2, Finset.mem_singleton] at hp; subst hp
            cases hsub : sub' [0] (by rw [hpG2]; exact Finset.mem_singleton_self _) with
            | mk rc subc =>
              have hmkc := (PreRun.isValidRun_mk A.rules rc subc).mp
                (hsub ▸ hmk'.2.2.2 [0] (by rw [hpG2]; exact Finset.mem_singleton_self _))
              have htgc : rc.target = 1 :=
                (by simpa [rG2, Rule.mkWTA_lhs, hsub] using
                  (hmk'.2.1 [0] (by rw [hpG2]; exact Finset.mem_singleton_self _)).symm :
                  0 < rkDeltaHom DeltaHom.g ∧ rc.target = 1).2
              have hrc : rc = rA2 := by
                rcases (hmemA rc).mp hmkc.1 with
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  first | rfl | (simp [rAf, rA1, rG1, rG2, rBad, rBotA, rBotG, rBotK,
                    Rule.mkWTA_target] at htgc)
              subst hrc
              exact PreRun.mk_eq_of_eq rfl fun _ hp' _ ↦
                False.elim (Finset.notMem_empty _ (hpA2 ▸ hp'))
          · exfalso
            have hsym := congrArg (fun t : GroundTree rkDeltaHom ↦ t.symAt []) hy
            rw [PreRun.yield_mk] at hsym
            simp only [rBad, lhsBad, binaryC, ga, unaryC, RankedTree.substAtVarsDep_node,
              RankedTree.symAt_node_nil] at hsym
            cases hsym
          · simp [rBotA, Rule.mkWTA_target] at htg
          · simp [rBotG, Rule.mkWTA_target] at htg
          · simp [rBotK, Rule.mkWTA_target] at htg
      · rintro (rfl | rfl)
        · refine ⟨?_, ?_, rfl⟩
          · rw [PreRun.isValidRun_mk]
            refine ⟨(hmemA _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
              fun q hq ↦ ?_, fun _ _ _ _ _ ↦ rfl, fun _ _ ↦
              isValidRun_mk_zeroC ((hmemA _).mpr (Or.inr (Or.inl rfl))) hpA1 _⟩
            rw [hpG1, Finset.mem_singleton] at hq; subst hq; rfl
          · dsimp only [ρ1, ga]
            rw [yield_mk_unaryC rG1 .g 0 rfl rfl _
              (by rw [hpG1]; exact Finset.mem_singleton_self _), yield_mk_zeroC rA1 .a rfl rfl]
        · refine ⟨?_, ?_, rfl⟩
          · rw [PreRun.isValidRun_mk]
            refine ⟨(hmemA _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
              fun q hq ↦ ?_, fun _ _ _ _ _ ↦ rfl, fun _ _ ↦
              isValidRun_mk_zeroC ((hmemA _).mpr (Or.inr (Or.inr (Or.inl rfl)))) hpA2 _⟩
            rw [hpG2, Finset.mem_singleton] at hq; subst hq; rfl
          · dsimp only [ρ2, ga]
            rw [yield_mk_unaryC rG2 .g 1 rfl rfl _
              (by rw [hpG2]; exact Finset.mem_singleton_self _), yield_mk_zeroC rA2 .a rfl rfl]
    have hne12 : ρ1 ≠ ρ2 := by
      intro h
      have hr := congrArg (fun x : PreRun rkDeltaHom (Fin 5) ↦ x.rootRule.lhs.varAt [0]) h
      dsimp only [ρ1, ρ2, rG1, rG2] at hr
      rw [PreRun.rootRule_mk, PreRun.rootRule_mk, Rule.mkWTA_lhs, Rule.mkWTA_lhs,
        RankedTree.varAt_node_cons, RankedTree.varAt_node_cons] at hr
      have hlt : 0 < rkDeltaHom DeltaHom.g := by decide
      simp only [hlt, ↓reduceDIte, RankedTree.varAt_var_nil, Option.some.injEq] at hr
      exact absurd hr (by decide)
    rw [hruns, Finset.sum_pair hne12]
    have hw1 : A.runWeight ρ1 = 1 := by
      rw [WTAh.runWeight_mk]
      have hg1 : A.wt rG1 = 1 := by
        dsimp only [A]; split_ifs with h
        · exfalso
          have h0 := congrArg (fun x : Rule rkDeltaHom (Fin 5) ↦ x.lhs.varAt [0]) h
          dsimp only [rG1, rG2] at h0
          rw [Rule.mkWTA_lhs, Rule.mkWTA_lhs,
            RankedTree.varAt_node_cons, RankedTree.varAt_node_cons] at h0
          have hlt : 0 < rkDeltaHom DeltaHom.g := by decide
          simp only [hlt, ↓reduceDIte, RankedTree.varAt_var_nil, Option.some.injEq] at h0
          exact absurd h0 (by decide)
        · rfl
      rw [hg1, one_mul]
      refine Finset.prod_eq_one fun _ _ ↦ ?_
      rw [WTAh.runWeight_mk]
      have ha1 : A.wt rA1 = 1 := by
        dsimp only [A]; split_ifs with h
        · exfalso; have := congrArg Rule.target h
          simp [rA1, rG2, Rule.mkWTA_target] at this
        · rfl
      rw [ha1, one_mul]
      refine Finset.prod_eq_one fun ⟨_, hq⟩ _ ↦ False.elim (Finset.notMem_empty _ (hpA1 ▸ hq))
    have hw2 : A.runWeight ρ2 = -1 := by
      rw [WTAh.runWeight_mk]
      have hg2 : A.wt rG2 = -1 := by dsimp only [A]; simp
      rw [hg2]
      have hprod : ∏ _p ∈ rG2.lhs.posVar.attach, A.runWeight ρA2 = 1 := by
        refine Finset.prod_eq_one fun _ _ ↦ ?_
        rw [WTAh.runWeight_mk]
        have ha2 : A.wt rA2 = 1 := by
          dsimp only [A]; split_ifs with h
          · exfalso; have := congrArg Rule.target h
            simp [rA2, rG2, Rule.mkWTA_target] at this
          · rfl
        rw [ha2, one_mul]
        refine Finset.prod_eq_one fun ⟨_, hq⟩ _ ↦ False.elim (Finset.notMem_empty _ (hpA2 ▸ hq))
      rw [hprod, mul_one]
    rw [hw1, hw2]; decide
  exact hwt_ne hwt_zero

end

end Papers.arxiv_2309_02761
