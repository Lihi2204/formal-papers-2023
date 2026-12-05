/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "On ideals in quantales --
   I", arXiv:2308.03069, https://arxiv.org/abs/2308.03069. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03069.Basic
public import Papers.arxiv_2308_03069.PrimeAndRadical

/-!
# Saturation of Multiplicatively Closed Subsets in Quantales

This module formalizes the saturation results at the end of Section 2.2 (`IQ.tex:856-885`) of
Amartya Goswami, *On ideals in quantales, I* (`arXiv:2308.03069`), together with compiling
counterexamples to the unguarded complement characterization in `IQ.tex:873`.

## Main declarations

- `isSaturatedMultClosed_saturation`: `saturation S` is the smallest saturated multiplicatively
  closed subset containing `S` (`IQ.tex:871`).
- `isSaturatedMultClosed_and_isUpperSet_iff_compl_eq_iUnion_prime`: repaired characterization of
  saturated upward-closed multiplicatively closed subsets via set-theoretic unions of prime
  ideals (`IQ.tex:873`).
- `not_compl_saturated_eq_ideal_sSup`, `not_isSaturatedMultClosed_compl_eq_iUnion_prime`:
  counterexamples showing why set-theoretic union (rather than ideal join `sSup`) and upward
  closure (`IsUpperSet S`) are both required.

## Source correspondence

- Proposition (`IQ.tex:867-875`): `isSaturatedMultClosed_saturation` (1),
  `isSaturatedMultClosed_and_isUpperSet_iff_compl_eq_iUnion_prime` (2),
  `not_compl_saturated_eq_ideal_sSup`, and `not_isSaturatedMultClosed_compl_eq_iUnion_prime`.
-/

public section

namespace Papers.arxiv_2308_03069

open scoped Quantale

section Saturation

private theorem mem_sSup_of_chain_sat {Q : Type*} [CompleteLattice Q] {c : Set (Order.Ideal Q)}
    (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) {x : Q} (hx : x ∈ sSup c) :
    ∃ J ∈ c, x ∈ J := by
  obtain ⟨J₀, hJ₀⟩ := hne
  let K : Order.Ideal Q :=
    { carrier := {a : Q | ∃ J ∈ c, a ∈ J}
      lower' := fun _ _ hab ⟨J, hJ, hb⟩ ↦ ⟨J, hJ, J.lower hab hb⟩
      nonempty' := ⟨⊥, J₀, hJ₀, J₀.bot_mem⟩
      directed' := fun a ⟨J₁, hJ₁, ha⟩ b ⟨J₂, hJ₂, hb⟩ ↦ by
        rcases hc.total hJ₁ hJ₂ with h12 | h21
        · exact ⟨a ⊔ b, ⟨J₂, hJ₂, J₂.sup_mem (h12 ha) hb⟩, le_sup_left, le_sup_right⟩
        · exact ⟨a ⊔ b, ⟨J₁, hJ₁, J₁.sup_mem ha (h21 hb)⟩, le_sup_left, le_sup_right⟩ }
  have hle : sSup c ≤ K := sSup_le fun J hJ a ha ↦ ⟨J, hJ, ha⟩
  exact hle hx

/-- Proposition (`IQ.tex:871`): for any multiplicatively closed subset `S`, `saturation S` is the
smallest saturated multiplicatively closed subset containing `S`. -/
theorem isSaturatedMultClosed_saturation {Q : Type*} [CommMonoid Q] [CompleteLattice Q]
    [IsIntegralQuantale Q] {S : Set Q} (hS : IsMultClosed S) :
    IsSaturatedMultClosed (saturation S) ∧ S ⊆ saturation S ∧
      ∀ T : Set Q, IsSaturatedMultClosed T → S ⊆ T → saturation S ⊆ T := by
  rw [isMultClosed_def] at hS
  have hsub : S ⊆ saturation S := fun s hs ↦
    mem_saturation_iff.mpr ⟨⊤, by rwa [← IsIntegralQuantale.one_eq_top, mul_one]⟩
  refine ⟨?_, hsub, ?_⟩
  · rw [isSaturatedMultClosed_def, isMultClosed_def]
    refine ⟨⟨hsub hS.1, ?_⟩, ?_⟩
    · intro x hx y hy
      obtain ⟨x', hx'⟩ := mem_saturation_iff.mp hx
      obtain ⟨y', hy'⟩ := mem_saturation_iff.mp hy
      refine mem_saturation_iff.mpr ⟨x' * y', ?_⟩
      have hassoc : (x * y) * (x' * y') = (x * x') * (y * y') := by ac_rfl
      rw [hassoc]
      exact hS.2 _ hx' _ hy'
    · intro x y hxy
      obtain ⟨z, hxyz⟩ := mem_saturation_iff.mp hxy
      refine ⟨mem_saturation_iff.mpr ⟨y * z, ?_⟩, mem_saturation_iff.mpr ⟨x * z, ?_⟩⟩
      · rwa [← mul_assoc]
      · have hassoc : y * (x * z) = (x * y) * z := by ac_rfl
        rwa [hassoc]
  · intro T hT hST x hx
    obtain ⟨y, hxy⟩ := mem_saturation_iff.mp hx
    exact (((isSaturatedMultClosed_def T).mp hT).2 x y (hST hxy)).1

/-- Proposition (`IQ.tex:873`, repaired): a multiplicatively closed subset `S` is saturated and
upward closed if and only if its complement `Sᶜ` is the set-theoretic union of a family of prime
ideals. -/
theorem isSaturatedMultClosed_and_isUpperSet_iff_compl_eq_iUnion_prime {Q : Type*} [CommMonoid Q]
    [CompleteLattice Q] [IsQuantale Q] [IsIntegralQuantale Q] {S : Set Q} (hS : IsMultClosed S) :
    (IsSaturatedMultClosed S ∧ IsUpperSet S) ↔
      ∃ ℱ : Set (Order.Ideal Q), (∀ P ∈ ℱ, IsPrimeIdeal P) ∧ Sᶜ = ⋃ P ∈ ℱ, (P : Set Q) := by
  constructor
  · rintro ⟨_, hUp⟩
    let ℱ : Set (Order.Ideal Q) := {P : Order.Ideal Q | IsPrimeIdeal P ∧ Disjoint (P : Set Q) S}
    refine ⟨ℱ, fun P hP ↦ hP.1, ?_⟩
    ext a
    simp only [Set.mem_compl_iff, Set.mem_iUnion, SetLike.mem_coe, exists_prop]
    constructor
    · intro haS
      let Ω : Set (Order.Ideal Q) := {I : Order.Ideal Q | a ∈ I ∧ Disjoint (I : Set Q) S}
      have hprin : Order.Ideal.principal a ∈ Ω := by
        refine ⟨Order.Ideal.mem_principal_self, Set.disjoint_left.mpr fun y hya hyS ↦ ?_⟩
        exact haS (hUp hya hyS)
      obtain ⟨P, hPprin, hmax⟩ := zorn_le_nonempty₀ Ω (fun c hcΩ hchain y hyc ↦ by
        refine ⟨sSup c, ⟨le_sSup hyc (hcΩ hyc).1, Set.disjoint_left.mpr fun z hzc hzS ↦ ?_⟩,
          fun w hw ↦ le_sSup hw⟩
        obtain ⟨J, hJc, hzJ⟩ := mem_sSup_of_chain_sat hchain ⟨y, hyc⟩ hzc
        exact Set.disjoint_left.mp (hcΩ hJc).2 hzJ hzS) (Order.Ideal.principal a) hprin
      refine ⟨P, ⟨isPrimeIdeal_of_maximal_disjoint hS ⟨hmax.1.2, fun J hJ hPJ ↦ hmax.2
        ⟨hPJ hmax.1.1, hJ⟩ hPJ⟩, hmax.1.2⟩, hPprin Order.Ideal.mem_principal_self⟩
    · rintro ⟨P, ⟨_, hdisj⟩, haP⟩ haS
      exact Set.disjoint_left.mp hdisj haP haS
  · rintro ⟨ℱ, _, hcompl⟩
    have hUp : IsUpperSet S := by
      intro y a hya hyS
      by_contra haS
      have ha_mem : a ∈ ⋃ P ∈ ℱ, (P : Set Q) := hcompl ▸ haS
      simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at ha_mem
      obtain ⟨P, hPℱ, haP⟩ := ha_mem
      have hy_compl : y ∈ Sᶜ := by
        rw [hcompl]
        simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]
        exact ⟨P, hPℱ, P.lower hya haP⟩
      exact hy_compl hyS
    rw [isSaturatedMultClosed_def]
    refine ⟨⟨hS, fun x y hxy ↦ ⟨hUp (mul_le_left x y) hxy, hUp (mul_le_right x y) hxy⟩⟩, hUp⟩

private abbrev SatBool2 := Set (Fin 2)

private instance instCommMonoidSatBool2 : CommMonoid SatBool2 where
  mul a b := a ∩ b
  mul_assoc := Set.inter_assoc
  one := Set.univ
  one_mul := Set.univ_inter
  mul_one := Set.inter_univ
  mul_comm := Set.inter_comm

private instance instIsQuantaleSatBool2 : IsQuantale SatBool2 where
  mul_sSup_distrib x S := by
    ext i
    simp [HMul.hMul, Mul.mul, Set.sSup_eq_sUnion, Set.mem_iUnion]
  sSup_mul_distrib S y := by
    ext i
    simp [HMul.hMul, Mul.mul, Set.sSup_eq_sUnion, Set.mem_iUnion]
    tauto

private instance instIsIntegralQuantaleSatBool2 : IsIntegralQuantale SatBool2 where
  one_eq_top := rfl

/-- Counterexample showing that in `IQ.tex:873`, `Sᶜ` for a saturated multiplicatively closed set
`S` is a union of prime ideals but need not equal the ideal join `sSup` of any family of prime
ideals: on `Q = Set (Fin 2)` (`* = ∩`), `S = {Set.univ}` is saturated multiplicatively closed and
`Sᶜ = P₀ ∪ P₁`, yet `Sᶜ` is not closed under `⊔` (`{0}, {1} ∈ Sᶜ` while `{0} ∪ {1} = Set.univ`). -/
theorem not_compl_saturated_eq_ideal_sSup :
    ∃ (Q : Type) (_ : CommMonoid Q) (_ : CompleteLattice Q) (_ : IsQuantale Q)
      (_ : IsIntegralQuantale Q) (S : Set Q),
      IsSaturatedMultClosed S ∧
      (∃ ℱ : Set (Order.Ideal Q), (∀ P ∈ ℱ, IsPrimeIdeal P) ∧ Sᶜ = ⋃ P ∈ ℱ, (P : Set Q)) ∧
      ¬ ∃ ℱ : Set (Order.Ideal Q),
        (∀ P ∈ ℱ, IsPrimeIdeal P) ∧ Sᶜ = ((sSup ℱ : Order.Ideal Q) : Set Q) := by
  let S : Set SatBool2 := {Set.univ}
  let P₀ : Order.Ideal SatBool2 := Order.Ideal.principal ({0} : SatBool2)
  let P₁ : Order.Ideal SatBool2 := Order.Ideal.principal ({1} : SatBool2)
  have hP₀ : IsPrimeIdeal P₀ := by
    rw [isPrimeIdeal_def]
    refine ⟨Order.Ideal.isProper_of_notMem (p := (Set.univ : SatBool2)) ?_, fun A B hAB ↦ ?_⟩
    · rw [Order.Ideal.mem_principal]
      intro h
      have : (1 : Fin 2) ∈ ({0} : SatBool2) := h (Set.mem_univ 1)
      simp at this
    · have hmem : A ∩ B ⊆ ({0} : SatBool2) := Order.Ideal.mem_principal.mp hAB
      by_cases hA : (1 : Fin 2) ∈ A <;> by_cases hB : (1 : Fin 2) ∈ B
      · have : (1 : Fin 2) ∈ ({0} : SatBool2) := hmem ⟨hA, hB⟩
        simp at this
      · right; rw [Order.Ideal.mem_principal]; intro i hBi
        fin_cases i
        · exact Set.mem_singleton 0
        · exact (hB hBi).elim
      · left; rw [Order.Ideal.mem_principal]; intro i hAi
        fin_cases i
        · exact Set.mem_singleton 0
        · exact (hA hAi).elim
      · left; rw [Order.Ideal.mem_principal]; intro i hAi
        fin_cases i
        · exact Set.mem_singleton 0
        · exact (hA hAi).elim
  have hP₁ : IsPrimeIdeal P₁ := by
    rw [isPrimeIdeal_def]
    refine ⟨Order.Ideal.isProper_of_notMem (p := (Set.univ : SatBool2)) ?_, fun A B hAB ↦ ?_⟩
    · rw [Order.Ideal.mem_principal]
      intro h
      have : (0 : Fin 2) ∈ ({1} : SatBool2) := h (Set.mem_univ 0)
      simp at this
    · have hmem : A ∩ B ⊆ ({1} : SatBool2) := Order.Ideal.mem_principal.mp hAB
      by_cases hA : (0 : Fin 2) ∈ A <;> by_cases hB : (0 : Fin 2) ∈ B
      · have : (0 : Fin 2) ∈ ({1} : SatBool2) := hmem ⟨hA, hB⟩
        simp at this
      · right; rw [Order.Ideal.mem_principal]; intro i hBi
        fin_cases i
        · exact (hB hBi).elim
        · exact Set.mem_singleton 1
      · left; rw [Order.Ideal.mem_principal]; intro i hAi
        fin_cases i
        · exact (hA hAi).elim
        · exact Set.mem_singleton 1
      · left; rw [Order.Ideal.mem_principal]; intro i hAi
        fin_cases i
        · exact (hA hAi).elim
        · exact Set.mem_singleton 1
  refine ⟨SatBool2, inferInstance, inferInstance, inferInstance, inferInstance, S, ?_, ?_, ?_⟩
  · rw [isSaturatedMultClosed_def, isMultClosed_def]
    refine ⟨⟨rfl, ?_⟩, ?_⟩
    · rintro _ rfl _ rfl; exact Set.inter_univ Set.univ
    · rintro A B hAB
      rw [Set.mem_singleton_iff] at hAB
      have hA : A = Set.univ := Set.eq_univ_iff_forall.mpr fun i ↦ (hAB.symm ▸ Set.mem_univ i).1
      have hB : B = Set.univ := Set.eq_univ_iff_forall.mpr fun i ↦ (hAB.symm ▸ Set.mem_univ i).2
      exact ⟨hA, hB⟩
  · refine ⟨{P₀, P₁}, fun P hP ↦ by rcases hP with rfl | rfl <;> assumption, ?_⟩
    ext A
    simp only [S, P₀, P₁, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion,
      Set.mem_insert_iff, exists_prop, exists_eq_or_imp, exists_eq_left, SetLike.mem_coe,
      Order.Ideal.mem_principal]
    constructor
    · intro hne
      by_cases h0 : (0 : Fin 2) ∈ A
      · by_cases h1 : (1 : Fin 2) ∈ A
        · exfalso; apply hne; ext i; fin_cases i <;> simp [h0, h1]
        · left; intro i hi; fin_cases i
          · exact rfl
          · exact (h1 hi).elim
      · right; intro i hi; fin_cases i
        · exact (h0 hi).elim
        · exact rfl
    · rintro (hle | hle) rfl
      · exact absurd (hle (Set.mem_univ (1 : Fin 2))) (by decide)
      · exact absurd (hle (Set.mem_univ (0 : Fin 2))) (by decide)
  · rintro ⟨ℱ, _, hEq⟩
    have h0 : ({0} : SatBool2) ∈ Sᶜ := fun h ↦ by
      have : (1 : Fin 2) ∈ ({0} : SatBool2) := h.symm ▸ Set.mem_univ 1
      simp at this
    have h1 : ({1} : SatBool2) ∈ Sᶜ := fun h ↦ by
      have : (0 : Fin 2) ∈ ({1} : SatBool2) := h.symm ▸ Set.mem_univ 0
      simp at this
    have h0' : ({0} : SatBool2) ∈ sSup ℱ := by
      change ({0} : SatBool2) ∈ ((sSup ℱ : Order.Ideal SatBool2) : Set SatBool2)
      rw [← hEq]; exact h0
    have h1' : ({1} : SatBool2) ∈ sSup ℱ := by
      change ({1} : SatBool2) ∈ ((sSup ℱ : Order.Ideal SatBool2) : Set SatBool2)
      rw [← hEq]; exact h1
    have hsup : ({0} ∪ {1} : SatBool2) ∈ sSup ℱ := (sSup ℱ).sup_mem h0' h1'
    have huniv : ({0} ∪ {1} : SatBool2) = Set.univ := by
      ext i; fin_cases i <;> simp
    rw [huniv] at hsup
    have htop_compl : (Set.univ : SatBool2) ∈ Sᶜ := by
      rw [hEq]; exact hsup
    exact htop_compl rfl

/-! #### Counterexample to `IQ.tex:873` without Upward Closure of `S` -/

private inductive DivQuantale : Type
  | bot : DivQuantale
  | ofNat : ℕ → DivQuantale

private def divLE : DivQuantale → DivQuantale → Prop
  | .bot, _ => True
  | .ofNat _, .bot => False
  | .ofNat m, .ofNat n => n ≤ m

private instance instLEDivQuantale : LE DivQuantale := ⟨divLE⟩

private instance instPartialOrderDivQuantale : PartialOrder DivQuantale where
  le := divLE
  lt a b := divLE a b ∧ ¬ divLE b a
  le_refl a := by cases a <;> simp [divLE]
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp only [divLE] at hab hbc ⊢
    · exact le_trans hbc hab
  le_antisymm a b hab hba := by
    rcases a with _ | m <;> rcases b with _ | n
    · rfl
    · exact False.elim hba
    · exact False.elim hab
    · exact congrArg DivQuantale.ofNat (le_antisymm hba hab)
  lt_iff_le_not_ge _ _ := Iff.rfl

private noncomputable def divSSup (S : Set DivQuantale) : DivQuantale := by
  classical
  exact if h : ∃ m : ℕ, DivQuantale.ofNat m ∈ S then
    .ofNat (sInf {m : ℕ | DivQuantale.ofNat m ∈ S})
  else .bot

private noncomputable def divSInf (S : Set DivQuantale) : DivQuantale := by
  classical
  exact if h : (.bot ∈ S) ∨ ∀ k : ℕ, ∃ m : ℕ, DivQuantale.ofNat m ∈ S ∧ k ≤ m then
    .bot
  else if hne : ∃ m : ℕ, DivQuantale.ofNat m ∈ S then
    .ofNat (sSup {m : ℕ | DivQuantale.ofNat m ∈ S})
  else .ofNat 0

private noncomputable instance instCompleteLatticeDivQuantale : CompleteLattice DivQuantale where
  sup a b := match a, b with
    | .bot, x => x
    | x, .bot => x
    | .ofNat m, .ofNat n => .ofNat (min m n)
  le_sup_left a b := by
    rcases a with _ | m <;> rcases b with _ | n
    · exact trivial
    · exact trivial
    · exact le_rfl
    · exact min_le_left m n
  le_sup_right a b := by
    rcases a with _ | m <;> rcases b with _ | n
    · exact trivial
    · exact le_rfl
    · exact trivial
    · exact min_le_right m n
  sup_le a b c hac hbc := by
    rcases a with _ | m <;> rcases b with _ | n <;> rcases c with _ | k
    · exact trivial
    · exact trivial
    · exact hbc
    · exact hbc
    · exact hac
    · exact hac
    · exact hac
    · change k ≤ min m n; exact le_min hac hbc
  inf a b := match a, b with
    | .bot, _ => .bot
    | _, .bot => .bot
    | .ofNat m, .ofNat n => .ofNat (max m n)
  inf_le_left a b := by
    rcases a with _ | m <;> rcases b with _ | n <;> first | exact trivial | exact le_max_left m n
  inf_le_right a b := by
    rcases a with _ | m <;> rcases b with _ | n <;> first | exact trivial | exact le_max_right m n
  le_inf a b c hab hac := by
    rcases a with _ | m <;> rcases b with _ | n <;> rcases c with _ | k
    · exact trivial
    · exact trivial
    · exact trivial
    · exact trivial
    · exact hab
    · exact hab
    · exact hac
    · change max n k ≤ m; exact max_le hab hac
  top := .ofNat 0
  le_top a := by
    cases a
    · exact trivial
    · exact Nat.zero_le _
  bot := .bot
  bot_le a := by cases a <;> trivial
  sSup := divSSup
  sInf := divSInf
  isLUB_sSup S := by
    classical
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · change divLE a (divSSup S); dsimp only [divSSup]; split_ifs with h
      · cases a with
        | bot => exact trivial
        | ofNat m => exact Nat.sInf_le ha
      · cases a with
        | bot => exact trivial
        | ofNat m => exact (h ⟨m, ha⟩).elim
    · change divLE (divSSup S) a; dsimp only [divSSup]; split_ifs with h
      · exact ha (Nat.sInf_mem (show {m : ℕ | DivQuantale.ofNat m ∈ S}.Nonempty from h))
      · cases a <;> exact trivial
  isGLB_sInf S := by
    classical
    have hbdd_of : ∀ (h : ¬ ((DivQuantale.bot ∈ S) ∨
        ∀ k : ℕ, ∃ m : ℕ, DivQuantale.ofNat m ∈ S ∧ k ≤ m)),
        BddAbove {m : ℕ | DivQuantale.ofNat m ∈ S} := fun h ↦ by
      push Not at h; obtain ⟨k₀, hk₀⟩ := h.2
      exact ⟨k₀, fun m hm ↦ le_of_not_gt fun hgt ↦ (hk₀ m hm).not_gt hgt⟩
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · change divLE (divSInf S) a; dsimp only [divSInf]; split_ifs with h1
      · cases a <;> exact trivial
      · next h2 =>
        cases a with
        | bot => exact (h1 (Or.inl ha)).elim
        | ofNat m => exact le_csSup (hbdd_of h1) ha
      · next h2 =>
        cases a with
        | bot => exact (h1 (Or.inl ha)).elim
        | ofNat m => exact (h2 ⟨m, ha⟩).elim
    · change divLE a (divSInf S); dsimp only [divSInf]; split_ifs with h1
      · cases a with
        | bot => exact trivial
        | ofNat m =>
          exfalso; rcases h1 with hbot | hunbdd
          · exact ha hbot
          · obtain ⟨q, hqS, hle⟩ := hunbdd (m + 1); have hqm : q ≤ m := ha hqS; omega
      · next h2 =>
        exact ha (Nat.sSup_mem (show {m : ℕ | DivQuantale.ofNat m ∈ S}.Nonempty from h2)
          (hbdd_of h1))
      · cases a with
        | bot => exact trivial
        | ofNat m => exact Nat.zero_le m

private def divMul : DivQuantale → DivQuantale → DivQuantale
  | .bot, _ => .bot
  | _, .bot => .bot
  | .ofNat m, .ofNat n => .ofNat ((m + 1) * (n + 1) - 1)

private theorem divMul_ofNat (m n : ℕ) :
    divMul (.ofNat m) (.ofNat n) = .ofNat ((m + 1) * (n + 1) - 1) := rfl

private instance instCommMonoidDivQuantale : CommMonoid DivQuantale where
  mul := divMul
  mul_assoc a b c := by
    rcases a with _ | m <;> rcases b with _ | n <;> rcases c with _ | k <;> try rfl
    change divMul (.ofNat ((m + 1) * (n + 1) - 1)) (.ofNat k) =
      divMul (.ofNat m) (.ofNat ((n + 1) * (k + 1) - 1))
    rw [divMul_ofNat, divMul_ofNat]
    have h1 : 1 ≤ (m + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos n)
    have h2 : 1 ≤ (n + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos k)
    rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2, mul_assoc]
  one := .ofNat 0
  one_mul a := by
    cases a with
    | bot => rfl
    | ofNat m => change divMul (.ofNat 0) (.ofNat m) = .ofNat m; simp [divMul_ofNat]
  mul_one a := by
    cases a with
    | bot => rfl
    | ofNat m => change divMul (.ofNat m) (.ofNat 0) = .ofNat m; simp [divMul_ofNat]
  mul_comm a b := by
    rcases a with _ | m <;> rcases b with _ | n <;> try rfl
    change divMul (.ofNat m) (.ofNat n) = divMul (.ofNat n) (.ofNat m)
    rw [divMul_ofNat, divMul_ofNat, mul_comm (m + 1) (n + 1)]

private theorem divQuantale_mul_mono {a b : DivQuantale} (hab : a ≤ b) (c : DivQuantale) :
    c * a ≤ c * b := by
  rcases c with _ | k
  · exact le_rfl
  · rcases a with _ | m
    · exact bot_le
    · rcases b with _ | n
      · exact hab.elim
      · change (k + 1) * (n + 1) - 1 ≤ (k + 1) * (m + 1) - 1
        exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ hab)) 1

private theorem sSup_divQuantale_eq_bot_or_mem (S : Set DivQuantale) :
    sSup S = ⊥ ∨ sSup S ∈ S := by
  classical
  change divSSup S = .bot ∨ divSSup S ∈ S
  dsimp only [divSSup]; split_ifs with h
  · exact Or.inr (Nat.sInf_mem (show {m : ℕ | DivQuantale.ofNat m ∈ S}.Nonempty from h))
  · exact Or.inl rfl

private instance instIsQuantaleDivQuantale : IsQuantale DivQuantale where
  mul_sSup_distrib x S := by
    apply le_antisymm _ (iSup₂_le fun s hs ↦ divQuantale_mul_mono (le_sSup hs) x)
    rcases sSup_divQuantale_eq_bot_or_mem S with hbot | hmem
    · rw [hbot]; have : x * (⊥ : DivQuantale) = ⊥ := by cases x <;> rfl
      rw [this]; exact bot_le
    · exact le_iSup₂ (f := fun s _ ↦ x * s) (sSup S) hmem
  sSup_mul_distrib S y := by
    rw [mul_comm]
    calc
      y * sSup S = ⨆ s ∈ S, y * s := by
        apply le_antisymm _ (iSup₂_le fun s hs ↦ divQuantale_mul_mono (le_sSup hs) y)
        rcases sSup_divQuantale_eq_bot_or_mem S with hbot | hmem
        · rw [hbot]; have : y * (⊥ : DivQuantale) = ⊥ := by cases y <;> rfl
          rw [this]; exact bot_le
        · exact le_iSup₂ (f := fun s _ ↦ y * s) (sSup S) hmem
      _ = ⨆ s ∈ S, s * y := iSup_congr fun s ↦ iSup_congr fun _ ↦ mul_comm y s

private instance instIsIntegralQuantaleDivQuantale : IsIntegralQuantale DivQuantale where
  one_eq_top := rfl

/-- Counterexample showing that without `IsUpperSet S`, a saturated multiplicatively closed subset
`S` of an integral commutative quantale need not have complement `Sᶜ` equal to a union of prime
ideals (`IQ.tex:873`): on `{⊥} ∪ {ofNat m | m : ℕ}` ordered by `m ≥ n` with `ofNat m * ofNat n =
ofNat ((m + 1)(n + 1) - 1)`, `S = {ofNat (2^k - 1) | k : ℕ}` is saturated multiplicatively closed,
yet `ofNat 3 ≤ ofNat 2` (`ofNat 3 ∈ S`, `ofNat 2 ∉ S`), so no union of ideals can equal `Sᶜ`. -/
theorem not_isSaturatedMultClosed_compl_eq_iUnion_prime :
    ∃ (Q : Type) (_ : CommMonoid Q) (_ : CompleteLattice Q) (_ : IsQuantale Q)
      (_ : IsIntegralQuantale Q) (S : Set Q),
      IsSaturatedMultClosed S ∧
      ¬ ∃ ℱ : Set (Order.Ideal Q),
        (∀ P ∈ ℱ, IsPrimeIdeal P) ∧ Sᶜ = ⋃ P ∈ ℱ, (P : Set Q) := by
  let S : Set DivQuantale := {x | ∃ k : ℕ, x = .ofNat (2 ^ k - 1)}
  refine ⟨DivQuantale, inferInstance, inferInstance, inferInstance, inferInstance,
    S, ?_, ?_⟩
  · rw [isSaturatedMultClosed_def, isMultClosed_def]
    refine ⟨⟨⟨0, rfl⟩, ?_⟩, ?_⟩
    · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩
      refine ⟨k₁ + k₂, ?_⟩
      change DivQuantale.ofNat ((2 ^ k₁ - 1 + 1) * (2 ^ k₂ - 1 + 1) - 1) =
        .ofNat (2 ^ (k₁ + k₂) - 1)
      rw [Nat.sub_add_cancel Nat.one_le_two_pow,
        Nat.sub_add_cancel Nat.one_le_two_pow, pow_add]
    · rintro a b ⟨k, hmul⟩
      rcases a with _ | m
      · cases hmul
      · rcases b with _ | n
        · cases hmul
        · change DivQuantale.ofNat ((m + 1) * (n + 1) - 1) = .ofNat (2 ^ k - 1) at hmul
          injection hmul with heq
          have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          have hmn1 : 1 ≤ (m + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos n)
          have hmul2 : (m + 1) * (n + 1) = 2 ^ k := by omega
          obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨n + 1, hmul2.symm⟩
          obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
            ⟨m + 1, by rw [mul_comm]; exact hmul2.symm⟩
          have hm_eq : m = 2 ^ i - 1 := by omega
          have hn_eq : n = 2 ^ j - 1 := by omega
          exact ⟨⟨i, congrArg DivQuantale.ofNat hm_eq⟩, ⟨j, congrArg DivQuantale.ofNat hn_eq⟩⟩
  · rintro ⟨ℱ, _, hcompl⟩
    have ha_notS : DivQuantale.ofNat 2 ∉ S := by
      rintro ⟨k, hk⟩
      injection hk with h2
      have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h3 : 2 ^ k = 3 := by omega
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp at h3
      · have heven : Even (2 ^ k) := even_iff_two_dvd.mpr (dvd_pow_self 2 hkpos.ne')
        have hodd : Odd (2 ^ k) := by rw [h3]; decide
        exact (Nat.not_odd_iff_even.mpr heven) hodd
    have ha_mem : DivQuantale.ofNat 2 ∈ ⋃ P ∈ ℱ, (P : Set DivQuantale) := hcompl ▸ ha_notS
    simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at ha_mem
    obtain ⟨P, hPℱ, haP⟩ := ha_mem
    have hle : DivQuantale.ofNat 3 ≤ .ofNat 2 := show 2 ≤ 3 by omega
    have hyP : DivQuantale.ofNat 3 ∈ P := P.lower hle haP
    have hy_compl : DivQuantale.ofNat 3 ∈ Sᶜ := by
      rw [hcompl]
      simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]
      exact ⟨P, hPℱ, hyP⟩
    exact hy_compl ⟨2, rfl⟩

end Saturation

end Papers.arxiv_2308_03069
