module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Anbarloei, "$\phi$-$(k,n)$-absorbing
   and $\phi$-$(k,n)$-absorbing primary hyperideals in a krasner $(m,n)$-hyperring",
   arXiv:2305.00364v1, https://arxiv.org/abs/2305.00364. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00364.Examples
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Non-Vacuity Witnesses and Source Discrepancy Counterexamples

This module constructs genuinely multivalued commutative Krasner $(m, n)$-hyperring non-vacuity
witnesses for all $m \ge 2$ and $n \ge 2$, together with machine-checked counterexamples for all
source discrepancies documented in `README.md#formalization-notes` (`arXiv:2305.00364v1`),
proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_00364.exists_nonSingleValued_isPhiAbsorbingPrimary_not_isAbsorbingPrimary`:
  joint intended-domain non-vacuity witness on genuinely multivalued commutative Krasner
  $(m, n)$-hyperrings for all $m \ge 2$ and $n \ge 2$.
- `Papers.arxiv_2305_00364.counterexample_thm35_improper_factor`,
  `counterexample_thm35_nonabsorbing_factor`: counterexamples for product properness hypotheses in
  Theorems 3.5 and 4.21.
- `Papers.arxiv_2305_00364.counterexample_weak3_without_le`,
  `counterexample_cor417_without_le`, `counterexample_cor418_without_le`: counterexamples for
  quotient inclusion $\phi(Q) \subseteq Q$ in Section 4.
- `Papers.arxiv_2305_00364.counterexample_nonunital_hom_comap`: counterexample for unitality of
  homomorphisms on preimages in Theorems 3.7(1) and 4.19(1).
- `Papers.arxiv_2305_00364.isLiteralStronglyPhiAbsorbingPrimary_vacuous`: vacuity of the literal
  set-difference condition in L317 whenever $\phi(Q)$ is a hyperideal.
-/

public section

namespace Papers.arxiv_2305_00364

open Hyperstructure

private lemma firstSub_two_two_eq : firstSub 2 2 = ({0, 1} : Finset (Fin 3)) := by
  ext i; fin_cases i <;> simp [firstSub_def]

private lemma card_two_fin3_eq :
    ∀ S : Finset (Fin 3), S.card = 2 → S = {0, 1} ∨ S = {1, 2} ∨ S = {0, 2} := by
  decide

/-! ### Section 3: Joint Intended-Domain Non-Vacuity Witnesses -/

private structure ThreeElemMN (m n : ℕ) : Type where
  val : ThreeElem
  deriving DecidableEq

private def threeElemMNEquiv (m n : ℕ) : ThreeElem ≃ ThreeElemMN m n where
  toFun a := ⟨a⟩
  invFun a := a.val
  left_inv _ := rfl
  right_inv a := by cases a; rfl

private instance instCommKrasnerHyperringThreeElemMN (m n : ℕ) :
    CommKrasnerHyperring (ThreeElemMN m n) :=
  (threeElemMNEquiv m n).commKrasnerHyperring

private instance instCommKrasnerMNHyperringThreeElemMN (m n : ℕ)
    [hm : Fact (2 ≤ m)] [hn : Fact (2 ≤ n)] :
    CommKrasnerMNHyperring m n (ThreeElemMN m n) :=
  CommKrasnerMNHyperring.ofCommKrasnerHyperring m n hm.out hn.out (ThreeElemMN m n)

/-- For every `m ≥ 2` and `n ≥ 2`, there exists a genuinely multivalued commutative Krasner
`(m, n)`-hyperring `R`, a proper hyperideal `Q`, a reduction function `φ`, and a hyperideal
`P ≤ Q` with `φ Q = some P` such that `Q` is `φ-(2, n)`-absorbing primary yet not
`(2, n)`-absorbing primary, with an explicit `φ-(2, n)` primary tuple `r`. -/
theorem exists_nonSingleValued_isPhiAbsorbingPrimary_not_isAbsorbingPrimary
    (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ (R : Type) (hR : CommKrasnerMNHyperring m n R),
      (∃ x : Fin m → R,
        ¬ (@CanonicalMAryHypergroup.hadd m R hR.toCanonicalMAryHypergroup x).Subsingleton) ∧
      ∃ (φ : @HyperidealFn m n R hR) (Q P : @Hyperideal m n R hR)
        (r : Fin (2 * (n - 1) + 1) → R),
        @IsReductionFn m n R hR φ ∧
        φ Q = some P ∧
        P ≤ Q ∧
        @IsPhiAbsorbingPrimary m n R hR φ 2 Q ∧
        ¬ @IsAbsorbingPrimary m n R hR 2 Q ∧
        @IsPhiPrimary m n R hR φ 2 Q r := by
  have _ : Fact (2 ≤ m) := ⟨hm⟩
  have _ : Fact (2 ≤ n) := ⟨hn⟩
  let N : ℕ := 2 * (n - 1) + 1
  have _ : Nonempty (Fin N) := ⟨⟨0, Nat.succ_pos _⟩⟩
  let R : Type := Fin N → ThreeElemMN m n
  let e0 : ThreeElemMN m n := ⟨.zero⟩
  let e1 : ThreeElemMN m n := ⟨.one⟩
  have he0 : @OfNat.ofNat (ThreeElemMN m n) 0
      (@Zero.toOfNat0 _ (instCommKrasnerMNHyperringThreeElemMN m n).toZero) = e0 :=
    CommKrasnerMNHyperring.ofCommKrasnerHyperring_zero hm hn
  have he1 : @OfNat.ofNat (ThreeElemMN m n) 1
      (@One.toOfNat1 _ (instCommKrasnerMNHyperringThreeElemMN m n).toOne) = e1 :=
    CommKrasnerMNHyperring.ofCommKrasnerHyperring_one hm hn
  refine ⟨R, inferInstance, ?_, ?_⟩
  · let u1 : R := fun _ ↦ e1
    refine ⟨pairPad (m := m) (0 : R) u1 u1, fun hsub ↦ ?_⟩
    have hbin : HyperAdd.hadd e1 e1 = Set.univ := by
      ext ⟨z⟩
      change (⟨z⟩ : ThreeElemMN m n) ∈ (threeElemMNEquiv m n) '' HyperAdd.hadd ThreeElem.one .one ↔
        True
      simp [threeElemMNEquiv]
    have hmem_all : ∀ w : R, w ∈ CanonicalMAryHypergroup.hadd (m := m)
        (pairPad (m := m) (0 : R) u1 u1) := fun w ↦ by
      rw [Pi.mem_hadd]; intro i
      have hpad : (fun k : Fin m ↦ pairPad (m := m) (0 : R) u1 u1 k i) =
          pairPad (m := m)
            (@OfNat.ofNat (ThreeElemMN m n) 0
              (@Zero.toOfNat0 _ (instCommKrasnerMNHyperringThreeElemMN m n).toZero)) e1 e1 := by
        funext k; simp only [pairPad_apply, u1]; split_ifs <;> rfl
      rw [hpad, ← binAdd_def, CommKrasnerMNHyperring.ofCommKrasnerHyperring_binAdd hm hn, hbin]
      trivial
    have hne : (fun _ : Fin N ↦ e0) ≠ u1 := fun heq ↦
      absurd (congrArg ThreeElemMN.val (congrFun heq ⟨0, Nat.succ_pos _⟩)) (by simp [e0, e1])
    exact hne (hsub (hmem_all _) (hmem_all _))
  · let φ : HyperidealFn m n R := botFn m n R
    let Q : Hyperideal m n R := ⊥
    let r : Fin N → R := fun j i ↦ if j = i then e0 else e1
    have hQne : Q ≠ ⊤ := by
      rw [Hyperideal.ne_top_iff_one_not_mem, Hyperideal.mem_bot]
      intro h10
      have hi := congrFun h10 ⟨0, Nat.succ_pos _⟩
      change @OfNat.ofNat (ThreeElemMN m n) 1
          (@One.toOfNat1 _ (instCommKrasnerMNHyperringThreeElemMN m n).toOne) =
        @OfNat.ofNat (ThreeElemMN m n) 0
          (@Zero.toOfNat0 _ (instCommKrasnerMNHyperringThreeElemMN m n).toZero) at hi
      rw [he1, he0] at hi
      exact absurd (congrArg ThreeElemMN.val hi) (by simp [e0, e1])
    have hr_gIter : gIter (m := m) (n := n) 2 r = 0 := by
      funext i
      rw [Pi.gIter_apply, CommKrasnerMNHyperring.ofCommKrasnerHyperring_gIter hm hn]
      change ∏ j : Fin N, r j i =
        @OfNat.ofNat (ThreeElemMN m n) 0
          (@Zero.toOfNat0 _ (instCommKrasnerMNHyperringThreeElemMN m n).toZero)
      rw [he0]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [r, e0]; rfl)
    have hcard_not_rad : ∀ S : Finset (Fin N), S.card = (2 - 1) * (n - 1) + 1 →
        CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∉ Q.radical := by
      intro S hScard hmem
      have hlt : S.card < Fintype.card (Fin N) := by simp only [Fintype.card_fin, N]; omega
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, i₀ ∉ S := by
        by_contra hall; push Not at hall
        rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ] at hlt
        exact Nat.lt_irrefl _ hlt
      have hprod_i₀ : CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r i₀ = e1 := by
        rw [Pi.finsetProd_apply]
        have hstep : ∀ T : Finset (Fin N), i₀ ∉ T →
            CommKrasnerMNHyperring.finsetProd (m := m) (n := n) T (fun j ↦ r j i₀) = e1 := by
          intro T; induction T using Finset.induction_on with
          | empty => intro _; rw [CommKrasnerMNHyperring.finsetProd_empty, he1]
          | @insert j T hj ih =>
            intro hiT
            have hji₀ : j ≠ i₀ := fun h ↦ hiT (h ▸ Finset.mem_insert_self j T)
            rw [CommKrasnerMNHyperring.finsetProd_insert hj,
              CommKrasnerMNHyperring.ofCommKrasnerHyperring_binMul hm hn,
              ih (fun h ↦ hiT (Finset.mem_insert_of_mem h))]
            simp only [r, hji₀, ↓reduceIte]; rfl
        exact hstep S hi₀
      rcases Hyperideal.mem_radical_iff_binPow.mp hmem with ⟨t, _, ht⟩
      have hti₀ := congrFun (Hyperideal.mem_bot.mp ht) i₀
      rw [Pi.binPow_apply, CommKrasnerMNHyperring.ofCommKrasnerHyperring_binPow hm hn,
        hprod_i₀] at hti₀
      change e1 ^ t = @OfNat.ofNat (ThreeElemMN m n) 0
          (@Zero.toOfNat0 _ (instCommKrasnerMNHyperringThreeElemMN m n).toZero) at hti₀
      have hone_pow : e1 ^ t = e1 := one_pow t
      rw [hone_pow, he0] at hti₀
      exact absurd (congrArg ThreeElemMN.val hti₀) (by simp [e0, e1])
    have hfirst_not_Q :
        CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub 2 n) r ∉ Q := fun hmem ↦
      hcard_not_rad (firstSub 2 n) (card_firstSub 2 n) (Q.le_radical hmem)
    refine ⟨φ, Q, Q, r, isReductionFn_botFn, botFn_apply Q, le_rfl, ?_, ?_, ?_⟩
    · rw [isPhiAbsorbingPrimary_iff]
      refine ⟨hQne, fun a ha hna ↦ ?_⟩
      rw [Hyperideal.mem_bot] at ha; rw [evalSet_botFn, Set.mem_singleton_iff] at hna
      exact absurd ha hna
    · rw [isAbsorbingPrimary_iff]
      rintro ⟨_, h⟩
      rcases h r (Hyperideal.mem_bot.mpr hr_gIter) with h1 | ⟨S, hScard, _, hSrad⟩
      · exact hfirst_not_Q h1
      · exact hcard_not_rad S hScard hSrad
    · rw [isPhiPrimary_iff]
      refine ⟨?_, hfirst_not_Q, fun S hScard _ ↦ hcard_not_rad S hScard⟩
      rw [evalSet_botFn, Set.mem_singleton_iff]; exact hr_gIter

/-! ### Section 4: Compiling Counterexamples for Source Discrepancies -/

section ErrataCounterexamples

private lemma zmod2_mul_eq_zero : ∀ {a b : ZMod 2}, a * b = 0 → a = 0 ∨ b = 0 := by decide

/-- File-local lifted commutative Krasner `(2, 2)`-hyperring structure on `ℤ`. -/
local instance (priority := low) instCommRingMN22Int : CommKrasnerMNHyperring 2 2 ℤ :=
  CommKrasnerMNHyperring.ofCommRing 2 2 le_rfl le_rfl ℤ

/-- File-local lifted commutative Krasner `(2, 2)`-hyperring structure on `ZMod 2`. -/
local instance (priority := low) instCommRingMN22ZMod2 : CommKrasnerMNHyperring 2 2 (ZMod 2) :=
  CommKrasnerMNHyperring.ofCommRing 2 2 le_rfl le_rfl (ZMod 2)

private lemma mem_spanSingleton_int_iff (d z : ℤ) :
    z ∈ Hyperideal.spanSingleton (m := 2) (n := 2) d ↔ d ∣ z := by
  rw [Hyperideal.mem_spanSingleton]
  simp only [CommKrasnerMNHyperring.ofCommRing_binMul le_rfl le_rfl]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, by rw [← hr, mul_comm]⟩, fun ⟨r, hr⟩ ↦ ⟨r, by rw [hr, mul_comm]⟩⟩

private lemma spanSingleton_int_ne_top {d : ℤ} (hd : ¬ (d ∣ (1 : ℤ))) :
    Hyperideal.spanSingleton (m := 2) (n := 2) d ≠ ⊤ := by
  rwa [Hyperideal.ne_top_iff_one_not_mem,
    CommKrasnerMNHyperring.ofCommRing_one le_rfl le_rfl, mem_spanSingleton_int_iff]

private lemma finsetProd_pair_int (r : Fin 3 → ℤ) (i j : Fin 3) (hij : i ≠ j) :
    CommKrasnerMNHyperring.finsetProd (m := 2) (n := 2) ({i, j} : Finset (Fin 3)) r =
      r i * r j := by
  rw [CommKrasnerMNHyperring.finsetProd_insert (by simp [hij]),
    CommKrasnerMNHyperring.finsetProd_singleton]
  exact CommKrasnerMNHyperring.ofCommRing_binMul le_rfl le_rfl (r i) (r j)

private lemma dvd_four_triple (a b c : ℤ) (h : 4 ∣ a * b * c) :
    4 ∣ a * b ∨ 4 ∣ b * c ∨ 4 ∣ a * c := by
  rw [Int.dvd_iff_emod_eq_zero] at h
  simp only [Int.dvd_iff_emod_eq_zero, Int.mul_emod a b, Int.mul_emod b c, Int.mul_emod a c]
  have hmod4 : ∀ x : ℤ, x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := fun x ↦ by
    have := Int.emod_nonneg x (by omega : (4 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < 4)
    omega
  have habc : (a % 4 * (b % 4) * (c % 4)) % 4 = 0 := by
    rw [Int.mul_emod (a % 4 * (b % 4)) (c % 4), Int.emod_emod, ← Int.mul_emod a b,
      ← Int.mul_emod (a * b) c, h]
  rcases hmod4 a with ha | ha | ha | ha <;> rcases hmod4 b with hb | hb | hb | hb <;>
    rcases hmod4 c with hc | hc | hc | hc <;> simp only [ha, hb, hc] at habc ⊢ <;> omega

private lemma zmod2_bot_ne_top : (⊥ : Hyperideal 2 2 (ZMod 2)) ≠ ⊤ := by
  rw [Hyperideal.ne_top_iff_one_not_mem, Hyperideal.mem_bot,
    CommKrasnerMNHyperring.ofCommRing_one le_rfl le_rfl,
    CommKrasnerMNHyperring.ofCommRing_zero le_rfl le_rfl]
  decide

/-- Counterexample for product hyperideals without factorwise properness: on
`(ZMod 2) × (ZMod 2)`, `Q = ⊥ × ⊤` is both `φ-(2, 2)`-absorbing and `φ-(2, 2)`-absorbing primary
for `φ = emptyFn × emptyFn`, even though its second coordinate factor is `⊤`. -/
theorem counterexample_thm35_improper_factor :
    let Q : Fin 2 → Hyperideal 2 2 (ZMod 2) := ![⊥, ⊤]
    let φ : ∀ _ : Fin 2, HyperidealFn 2 2 (ZMod 2) := fun _ ↦ emptyFn 2 2 (ZMod 2)
    IsPhiAbsorbing (piFn φ) 2 (piHyperideal Q) ∧
      IsPhiAbsorbingPrimary (piFn φ) 2 (piHyperideal Q) ∧
      Q 1 = ⊤ := by
  intro Q φ
  let z0 : ZMod 2 := @OfNat.ofNat (ZMod 2) 0 (@Zero.toOfNat0 (ZMod 2) (ZMod.commRing 2).toZero)
  have h0eq :
      @OfNat.ofNat (ZMod 2) 0 (@Zero.toOfNat0 (ZMod 2) instCommRingMN22ZMod2.toZero) = z0 :=
    CommKrasnerMNHyperring.ofCommRing_zero le_rfl le_rfl
  have hQne : piHyperideal Q ≠ ⊤ := piHyperideal_ne_top_iff.mpr ⟨0, zmod2_bot_ne_top⟩
  have hpair : ∀ (r : Fin 3 → Fin 2 → ZMod 2) (i j : Fin 3), i ≠ j →
      CommKrasnerMNHyperring.finsetProd (m := 2) (n := 2) ({i, j} : Finset (Fin 3)) r 0 =
        r i 0 * r j 0 := fun r i j hij ↦ by
    rw [Pi.finsetProd_apply, CommKrasnerMNHyperring.finsetProd_insert (by simp [hij]),
      CommKrasnerMNHyperring.finsetProd_singleton]
    exact CommKrasnerMNHyperring.ofCommRing_binMul le_rfl le_rfl (r i 0) (r j 0)
  have hmem_pi : ∀ x : Fin 2 → ZMod 2, x ∈ piHyperideal Q ↔ x 0 = z0 := fun x ↦ by
    rw [mem_piHyperideal]
    refine ⟨fun hx ↦ (Hyperideal.mem_bot.mp (hx 0)).trans h0eq, fun hx0 i ↦ ?_⟩
    fin_cases i
    · exact Hyperideal.mem_bot.mpr (hx0.trans h0eq.symm)
    · exact Hyperideal.mem_top (x 1)
  have habs : IsPhiAbsorbing (piFn φ) 2 (piHyperideal Q) := by
    rw [isPhiAbsorbing_iff]
    refine ⟨hQne, fun r hr _ ↦ ?_⟩
    rw [hmem_pi, Pi.gIter_apply, CommKrasnerMNHyperring.ofCommRing_gIter le_rfl le_rfl,
      Fin.prod_univ_three] at hr
    by_cases h01 : r 0 0 * r 1 0 = z0
    · exact ⟨{0, 1}, by decide, (hmem_pi _).mpr (by rwa [hpair r 0 1 (by decide)])⟩
    · have hr2 : r 2 0 = z0 := (zmod2_mul_eq_zero hr).resolve_left h01
      refine ⟨{1, 2}, by decide, ?_⟩
      rw [hmem_pi, hpair r 1 2 (by decide), hr2]; exact mul_zero (r 1 0)
  refine ⟨habs, ?_, rfl⟩
  rw [isPhiAbsorbingPrimary_iff]
  refine ⟨hQne, fun r hr hnot ↦ ?_⟩
  rcases (isPhiAbsorbing_iff.mp habs).2 r hr hnot with ⟨S, hScard, hSQ⟩
  by_cases hS : S = firstSub 2 2
  · exact Or.inl (hS ▸ hSQ)
  · exact Or.inr ⟨S, hScard, hS, (piHyperideal Q).le_radical hSQ⟩

/-- Counterexample for product hyperideals without factorwise properness: on `ℤ × ℤ`,
`Q = (4ℤ) × ⊤` is `φ-(2, 2)`-absorbing for `φ = emptyFn × emptyFn`, yet `Q 0 = 4ℤ` is not
`φ 0-(1, 2)`-absorbing and `Q 1 = ⊤`. -/
theorem counterexample_thm35_nonabsorbing_factor :
    let Q : Fin 2 → Hyperideal 2 2 ℤ := ![Hyperideal.spanSingleton 4, ⊤]
    let φ : ∀ _ : Fin 2, HyperidealFn 2 2 ℤ := fun _ ↦ emptyFn 2 2 ℤ
    IsPhiAbsorbing (piFn φ) 2 (piHyperideal Q) ∧
      ¬ IsPhiAbsorbing (φ 0) 1 (Q 0) ∧
      Q 1 = ⊤ := by
  intro Q φ
  have hmem_pi : ∀ x : Fin 2 → ℤ, x ∈ piHyperideal Q ↔ 4 ∣ x 0 := fun x ↦ by
    rw [mem_piHyperideal]
    refine ⟨fun hx ↦ (mem_spanSingleton_int_iff 4 (x 0)).mp (hx 0), fun hx0 i ↦ ?_⟩
    fin_cases i
    · exact (mem_spanSingleton_int_iff 4 (x 0)).mpr hx0
    · exact Hyperideal.mem_top (x 1)
  have hpair : ∀ (r : Fin 3 → Fin 2 → ℤ) (i j : Fin 3), i ≠ j →
      CommKrasnerMNHyperring.finsetProd (m := 2) (n := 2) ({i, j} : Finset (Fin 3)) r 0 =
        r i 0 * r j 0 := fun r i j hij ↦ by
    rw [Pi.finsetProd_apply, CommKrasnerMNHyperring.finsetProd_insert (by simp [hij]),
      CommKrasnerMNHyperring.finsetProd_singleton]
    exact CommKrasnerMNHyperring.ofCommRing_binMul le_rfl le_rfl (r i 0) (r j 0)
  refine ⟨?_, ?_, rfl⟩
  · rw [isPhiAbsorbing_iff]
    refine ⟨piHyperideal_ne_top_iff.mpr ⟨0, spanSingleton_int_ne_top (by omega)⟩, fun r hr _ ↦ ?_⟩
    rw [hmem_pi, Pi.gIter_apply, CommKrasnerMNHyperring.ofCommRing_gIter le_rfl le_rfl,
      Fin.prod_univ_three] at hr
    rcases dvd_four_triple (r 0 0) (r 1 0) (r 2 0) hr with h01 | h12 | h02
    · exact ⟨{0, 1}, by decide, (hmem_pi _).mpr (by rwa [hpair r 0 1 (by decide)])⟩
    · exact ⟨{1, 2}, by decide, (hmem_pi _).mpr (by rwa [hpair r 1 2 (by decide)])⟩
    · exact ⟨{0, 2}, by decide, (hmem_pi _).mpr (by rwa [hpair r 0 2 (by decide)])⟩
  · simp only [φ, Q, Matrix.cons_val_zero, isPhiAbsorbing_emptyFn_iff, isAbsorbing_iff]
    rintro ⟨_, h⟩
    let r : Fin (1 * (2 - 1) + 1) → ℤ := ![(2 : ℤ), 2]
    have hr : gIter (m := 2) (n := 2) 1 r ∈
        Hyperideal.spanSingleton (m := 2) (n := 2) (4 : ℤ) := by
      rw [CommKrasnerMNHyperring.ofCommRing_gIter le_rfl le_rfl, Fin.prod_univ_two,
        mem_spanSingleton_int_iff]
      norm_num [r]
    rcases h r hr with ⟨S, hScard, hSmem⟩
    rcases Finset.card_eq_one.mp (by simpa using hScard) with ⟨i, rfl⟩
    rw [CommKrasnerMNHyperring.finsetProd_singleton, mem_spanSingleton_int_iff] at hSmem
    fin_cases i <;> norm_num [r] at hSmem

private lemma pow_mod_eq_one {z m : ℤ} (hm : 1 < m) (hz : z % m = 1) (t : ℕ) :
    z ^ t % m = 1 := by
  induction t with
  | zero => rw [pow_zero]; exact Int.emod_eq_of_lt (by omega) hm
  | succ k ih => rw [pow_succ, Int.mul_emod, ih, hz, one_mul]; exact Int.emod_eq_of_lt (by omega) hm

/-- Counterexample showing that without `P ≤ Q` (`φ Q = some P`), annihilation of a
`φ-(2, 2)` primary tuple against `Q` into `evalSet φ Q` fails: on `ℤ`, `Q = 4ℤ` and
`φ = fun _ ↦ some (3ℤ)` satisfy `IsPhiAbsorbingPrimary φ 2 Q` and `IsPhiPrimary22 φ Q 3 1 1`,
yet `4 ∈ Q` and `binMul (binMul 1 1) 4 ∉ evalSet φ Q`. -/
theorem counterexample_weak3_without_le :
    let Q : Hyperideal 2 2 ℤ := Hyperideal.spanSingleton 4
    let P : Hyperideal 2 2 ℤ := Hyperideal.spanSingleton 3
    let φ : HyperidealFn 2 2 ℤ := fun _ ↦ some P
    φ Q = some P ∧
      ¬ (P ≤ Q) ∧
      IsPhiAbsorbingPrimary φ 2 Q ∧
      IsPhiPrimary22 φ Q 3 1 1 ∧
      (4 : ℤ) ∈ Q ∧
      binMul (m := 2) (n := 2) (binMul (m := 2) (n := 2) (1 : ℤ) 1) 4 ∉ evalSet φ Q := by
  intro Q P φ
  have hodd_not_rad : ∀ z : ℤ, z % 2 = 1 → z ∉ Q.radical := fun z hz hrad ↦ by
    rcases Hyperideal.mem_radical_iff_binPow.mp hrad with ⟨t, _, ht⟩
    rw [CommKrasnerMNHyperring.ofCommRing_binPow le_rfl le_rfl, mem_spanSingleton_int_iff] at ht
    rcases ht with ⟨c, hc⟩
    have hmod : z ^ t % 2 = (4 * c) % 2 := congrArg (· % 2) hc
    rw [pow_mod_eq_one (by omega) hz t] at hmod; omega
  refine ⟨rfl, fun hle ↦ ?_, ?_, ?_, Hyperideal.self_mem_spanSingleton 4, ?_⟩
  · have h3 := (mem_spanSingleton_int_iff 4 3).mp (hle (Hyperideal.self_mem_spanSingleton 3))
    omega
  · refine IsAbsorbingPrimary.isPhiAbsorbingPrimary ?_ φ
    rw [isAbsorbingPrimary_iff]
    refine ⟨spanSingleton_int_ne_top (by omega), fun r hr ↦ ?_⟩
    rw [CommKrasnerMNHyperring.ofCommRing_gIter le_rfl le_rfl, Fin.prod_univ_three,
      mem_spanSingleton_int_iff] at hr
    rcases dvd_four_triple (r 0) (r 1) (r 2) hr with h01 | h12 | h02
    · exact Or.inl <| by
        rwa [firstSub_two_two_eq, finsetProd_pair_int r 0 1 (by decide), mem_spanSingleton_int_iff]
    · exact Or.inr ⟨{1, 2}, by decide, by rw [firstSub_two_two_eq]; decide, Q.le_radical <| by
        rwa [finsetProd_pair_int r 1 2 (by decide), mem_spanSingleton_int_iff]⟩
    · exact Or.inr ⟨{0, 2}, by decide, by rw [firstSub_two_two_eq]; decide, Q.le_radical <| by
        rwa [finsetProd_pair_int r 0 2 (by decide), mem_spanSingleton_int_iff]⟩
  · rw [isPhiPrimary22_iff]
    simp only [CommKrasnerMNHyperring.ofCommRing_binMul le_rfl le_rfl,
      evalSet_eq_coe_of_some (rfl : φ Q = some P), SetLike.mem_coe]
    refine ⟨?_, ?_, hodd_not_rad 1 (by omega), hodd_not_rad 3 (by omega)⟩
    · change (3 * 1 * 1 : ℤ) ∈ P; rw [mem_spanSingleton_int_iff]; omega
    · change (3 * 1 : ℤ) ∉ Q; rw [mem_spanSingleton_int_iff]; omega
  · rw [evalSet_eq_coe_of_some (rfl : φ Q = some P), SetLike.mem_coe,
      CommKrasnerMNHyperring.ofCommRing_binMul le_rfl le_rfl,
      CommKrasnerMNHyperring.ofCommRing_binMul le_rfl le_rfl, mem_spanSingleton_int_iff]
    omega

private lemma ten_not_mem_radical_span30 :
    (10 : ℤ) ∉ (Hyperideal.spanSingleton (m := 2) (n := 2) (30 : ℤ)).radical := by
  intro hrad
  rcases Hyperideal.mem_radical_iff_binPow.mp hrad with ⟨t, _, ht⟩
  rw [CommKrasnerMNHyperring.ofCommRing_binPow le_rfl le_rfl, mem_spanSingleton_int_iff] at ht
  rcases ht with ⟨c, hc⟩
  have hmod : (10 : ℤ) ^ t % 3 = (30 * c) % 3 := congrArg (· % 3) hc
  rw [pow_mod_eq_one (by omega) (by omega) t] at hmod; omega

private lemma not_isAbsorbingPrimary_span30 :
    ¬ IsAbsorbingPrimary 2 (Hyperideal.spanSingleton (m := 2) (n := 2) (30 : ℤ)) := by
  rw [isAbsorbingPrimary_iff]
  rintro ⟨_, h⟩
  let r : Fin 3 → ℤ := ![(2 : ℤ), 3, 5]
  have hr : gIter (m := 2) (n := 2) 2 r ∈
      Hyperideal.spanSingleton (m := 2) (n := 2) (30 : ℤ) := by
    rw [CommKrasnerMNHyperring.ofCommRing_gIter le_rfl le_rfl, Fin.prod_univ_three,
      mem_spanSingleton_int_iff]
    norm_num [r]
  rcases h r hr with hfirst | ⟨S, hScard, hSne, hSrad⟩
  · rw [firstSub_two_two_eq, finsetProd_pair_int r 0 1 (by decide),
      mem_spanSingleton_int_iff] at hfirst
    norm_num [r] at hfirst
  · rcases card_two_fin3_eq S hScard with rfl | rfl | rfl
    · exact hSne firstSub_two_two_eq.symm
    · rw [finsetProd_pair_int r 1 2 (by decide), show r 1 * r 2 = 15 by norm_num [r]] at hSrad
      rcases Hyperideal.mem_radical_iff_binPow.mp hSrad with ⟨t, _, ht⟩
      rw [CommKrasnerMNHyperring.ofCommRing_binPow le_rfl le_rfl, mem_spanSingleton_int_iff] at ht
      rcases ht with ⟨c, hc⟩
      have hmod : (15 : ℤ) ^ t % 2 = (30 * c) % 2 := congrArg (· % 2) hc
      rw [pow_mod_eq_one (by omega) (by omega) t] at hmod; omega
    · rw [finsetProd_pair_int r 0 2 (by decide), show r 0 * r 2 = 10 by norm_num [r]] at hSrad
      exact ten_not_mem_radical_span30 hSrad

/-- Counterexample showing that radical equality `Q.radical = P.radical` fails without `P ≤ Q`:
on `ℤ`, `Q = 30ℤ` and `φ = fun _ ↦ some (10ℤ)` satisfy `IsPhiAbsorbingPrimary φ 2 Q` and
`¬ IsAbsorbingPrimary 2 Q`, yet `Q.radical ≠ (10ℤ).radical`. -/
theorem counterexample_cor417_without_le :
    let Q : Hyperideal 2 2 ℤ := Hyperideal.spanSingleton 30
    let P : Hyperideal 2 2 ℤ := Hyperideal.spanSingleton 10
    let φ : HyperidealFn 2 2 ℤ := fun _ ↦ some P
    φ Q = some P ∧
      ¬ (P ≤ Q) ∧
      IsPhiAbsorbingPrimary φ 2 Q ∧
      ¬ IsAbsorbingPrimary 2 Q ∧
      Q.radical ≠ P.radical := by
  intro Q P φ
  refine ⟨rfl, fun hle ↦ ?_, ?_, not_isAbsorbingPrimary_span30, fun heq ↦ ?_⟩
  · have h10 := (mem_spanSingleton_int_iff 30 10).mp (hle (Hyperideal.self_mem_spanSingleton 10))
    omega
  · rw [isPhiAbsorbingPrimary_iff]
    refine ⟨spanSingleton_int_ne_top (by omega), fun r hr hnot ↦ False.elim (hnot ?_)⟩
    rw [evalSet_eq_coe_of_some (rfl : φ Q = some P), SetLike.mem_coe, mem_spanSingleton_int_iff]
    have hr30 : 30 ∣ gIter (m := 2) (n := 2) 2 r := (mem_spanSingleton_int_iff 30 _).mp hr
    omega
  · exact ten_not_mem_radical_span30
      (heq ▸ P.le_radical (Hyperideal.self_mem_spanSingleton 10))

/-- Counterexample showing that lifting from `IsAbsorbing 1 P.radical` fails without `P ≤ Q`:
on `ℤ`, `Q = 30ℤ` and `φ = fun _ ↦ some (2ℤ)` satisfy `Q ≠ ⊤`, `IsAbsorbing 1 P.radical`, and
`IsPhiAbsorbingPrimary φ 2 Q`, yet `¬ IsAbsorbingPrimary 2 Q`. -/
theorem counterexample_cor418_without_le :
    let Q : Hyperideal 2 2 ℤ := Hyperideal.spanSingleton 30
    let P : Hyperideal 2 2 ℤ := Hyperideal.spanSingleton 2
    let φ : HyperidealFn 2 2 ℤ := fun _ ↦ some P
    φ Q = some P ∧
      ¬ (P ≤ Q) ∧
      Q ≠ ⊤ ∧
      IsAbsorbing 1 P.radical ∧
      IsPhiAbsorbingPrimary φ 2 Q ∧
      ¬ IsAbsorbingPrimary 2 Q := by
  intro Q P φ
  have hQne : Q ≠ ⊤ := spanSingleton_int_ne_top (by omega)
  have hPprime : P.IsPrime := by
    rw [Hyperideal.isPrime_iff_binMul]
    refine ⟨spanSingleton_int_ne_top (by omega), fun a b hab ↦ ?_⟩
    rw [CommKrasnerMNHyperring.ofCommRing_binMul le_rfl le_rfl, mem_spanSingleton_int_iff,
      Int.dvd_iff_emod_eq_zero, Int.mul_emod] at hab
    rw [mem_spanSingleton_int_iff, mem_spanSingleton_int_iff,
      Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
    have := Int.emod_nonneg a (by omega : (2 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < 2)
    have := Int.emod_nonneg b (by omega : (2 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos b (by omega : (0 : ℤ) < 2)
    have hcases : (a % 2 = 0 ∨ a % 2 = 1) ∧ (b % 2 = 0 ∨ b % 2 = 1) := by omega
    rcases hcases with ⟨ha | ha, hb | hb⟩ <;> rw [ha, hb] at hab ⊢ <;> omega
  refine ⟨rfl, fun hle ↦ ?_, hQne, ?_, ?_, not_isAbsorbingPrimary_span30⟩
  · have h2 := (mem_spanSingleton_int_iff 30 2).mp (hle (Hyperideal.self_mem_spanSingleton 2))
    omega
  · rw [isAbsorbing_one_iff_isPrime, hPprime.radical_eq]; exact hPprime
  · rw [isPhiAbsorbingPrimary_iff]
    refine ⟨hQne, fun r hr hnot ↦ False.elim (hnot ?_)⟩
    rw [evalSet_eq_coe_of_some (rfl : φ Q = some P), SetLike.mem_coe, mem_spanSingleton_int_iff]
    have hr30 : 30 ∣ gIter (m := 2) (n := 2) 2 r := (mem_spanSingleton_int_iff 30 _).mp hr
    omega

/-- Counterexample showing that non-unital maps preserving hyperaddition, multiplication, and `0`
need not pull proper `φ`-absorbing hyperideals back to proper hyperideals: on `ZMod 2`, the
constant zero map `h = fun _ ↦ 0` preserves `hadd`, `hmul`, and `0`, while `⊥` is
`emptyFn-(1, 2)`-absorbing yet `h ⁻¹' ⊥ = Set.univ`. -/
theorem counterexample_nonunital_hom_comap :
    let h : ZMod 2 → ZMod 2 := fun _ ↦ 0
    (∀ a : Fin 2 → ZMod 2,
      h '' CanonicalMAryHypergroup.hadd a = CanonicalMAryHypergroup.hadd (h ∘ a)) ∧
      (∀ b : Fin 2 → ZMod 2,
        h (KrasnerMNHyperring.hmul 2 b) = KrasnerMNHyperring.hmul 2 (h ∘ b)) ∧
      h 0 = 0 ∧
      IsPhiAbsorbing (emptyFn 2 2 (ZMod 2)) 1 (⊥ : Hyperideal 2 2 (ZMod 2)) ∧
      h ⁻¹' ((⊥ : Hyperideal 2 2 (ZMod 2)) : Set (ZMod 2)) = Set.univ := by
  intro h
  let z0 : ZMod 2 := @OfNat.ofNat (ZMod 2) 0 (@Zero.toOfNat0 (ZMod 2) (ZMod.commRing 2).toZero)
  have h0eq :
      @OfNat.ofNat (ZMod 2) 0 (@Zero.toOfNat0 (ZMod 2) instCommRingMN22ZMod2.toZero) = z0 :=
    CommKrasnerMNHyperring.ofCommRing_zero le_rfl le_rfl
  refine ⟨fun a ↦ ?_, fun b ↦ ?_, rfl, ?_, ?_⟩
  · rw [CommKrasnerMNHyperring.ofCommRing_hadd le_rfl le_rfl,
      CommKrasnerMNHyperring.ofCommRing_hadd le_rfl le_rfl]
    simp [h, h0eq, z0]
  · rw [CommKrasnerMNHyperring.ofCommRing_hmul le_rfl le_rfl,
      CommKrasnerMNHyperring.ofCommRing_hmul le_rfl le_rfl, Fin.prod_univ_two]
    simp [h, h0eq, z0]
  · rw [isPhiAbsorbing_emptyFn_iff, isAbsorbing_one_iff_isPrime, Hyperideal.isPrime_iff_binMul]
    refine ⟨zmod2_bot_ne_top, fun a b hab ↦ ?_⟩
    rw [CommKrasnerMNHyperring.ofCommRing_binMul le_rfl le_rfl, Hyperideal.mem_bot, h0eq] at hab
    simp only [Hyperideal.mem_bot, h0eq]; exact zmod2_mul_eq_zero hab
  · ext x
    simp only [Set.mem_preimage, SetLike.mem_coe, Hyperideal.mem_bot, Set.mem_univ, h]

end ErrataCounterexamples

/-- Whenever `Q ≠ ⊤` and `(φ Q).isSome`, the literal set-difference condition
`g(J_1^{kn - k + 1}) ⊆ Q \ φ(Q)` in `IsLiteralStronglyPhiAbsorbingPrimary` is vacuously satisfied
because `0` lies in both `gIterSet k J` and `evalSet φ Q`. -/
theorem isLiteralStronglyPhiAbsorbingPrimary_vacuous {m n : ℕ} {R : Type*}
    [CommKrasnerMNHyperring m n R] (φ : HyperidealFn m n R) (k : ℕ)
    {Q : Hyperideal m n R} (hQ : Q ≠ ⊤) (hφ : (φ Q).isSome) :
    IsLiteralStronglyPhiAbsorbingPrimary φ k Q := by
  rw [isLiteralStronglyPhiAbsorbingPrimary_iff]
  refine ⟨hQ, fun J hsub ↦ False.elim ?_⟩
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp hφ
  have h0_gIter : (0 : R) ∈ gIterSet (m := m) (n := n) k (fun i ↦ (J i : Set R)) :=
    mem_gIterSet.mpr ⟨fun _ ↦ 0, fun i ↦ (J i).zero_mem, Hyperideal.mem_bot.mp
      (Hyperideal.gIter_mem_of_mem (⊥ : Hyperideal m n R)
        ⟨0, Nat.succ_pos _⟩ (Hyperideal.zero_mem ⊥))⟩
  have h0_diff := hsub h0_gIter
  rw [Set.mem_sdiff, evalSet_eq_coe_of_some hP, SetLike.mem_coe] at h0_diff
  exact h0_diff.2 P.zero_mem

end Papers.arxiv_2305_00364
