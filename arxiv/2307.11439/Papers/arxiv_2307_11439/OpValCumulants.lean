module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_11439.NcExtension

import Mathlib.Algebra.BigOperators.Fin

/-!
# Operator-Valued $\mathfrak{S}_k$-Free Cumulants

Recursive definition of the $\mathfrak{S}_k$-free cumulants $\mathcal{K}_n$, moment-cumulant
identity, uniqueness, low-order formulas ($\mathcal{K}_1$, $\mathcal{K}_2$, adjoint symmetry),
and full $\mathbb{C}[\mathfrak{S}_k]$-bimodule multilinearity for both $\mathcal{K}_n$ and
$\mathcal{K}_\xi$.

## Main declarations

- `opValCumulant`: $\mathfrak{S}_k$-free cumulants $\mathcal{K}_n$.
- `condExp_listProd_eq_sum_opValCumulant`, `opValCumulant_unique`: moment-cumulant formula and
  uniqueness.
- `opValCumulant_one`, `opValCumulant_two`, `opValCumulant_two_star`: low-order formulas and
  `\eqref{Eq:DefSigmaCov}`.
- `opValCumulant_update_add`, `opValCumulant_update_smul`, `opValCumulant_mul_middle`,
  `opValCumulant_mul_outer`, and `ncExtension_opValCumulant_*`: bimodule multilinearity laws.

## Source correspondence

Formalizes Definition-Proposition `\label{Def:Cumulants}` and formula `\eqref{Eq:DefSigmaCov}`
in Section 2.1 of `arXiv:2307.11439v1`.

## Formalization Notes

None.
-/

public section

open Finset TauCeti

namespace Papers.arxiv_2307_11439

local notation3 "SkAlg " k:arg => MonoidAlgebra ℂ (Equiv.Perm (Fin k))
local notation3 "NCFin " n:arg => NoncrossingPartition (univ : Finset (Fin n))

section OpValCumulants

open scoped SkGroupAlgStar

private lemma list_ofFn_prod_update {n : ℕ} {A : Type*} [Monoid A] (a : Fin n → A) (p : Fin n) :
    ∃ l r : A, ∀ z : A, (List.ofFn (Function.update a p z)).prod = l * z * r := by
  induction n with
  | zero => exact p.elim0
  | succ m ih =>
    refine Fin.cases ⟨1, (List.ofFn (a ∘ Fin.succ)).prod, fun z ↦ ?_⟩ (fun q ↦ ?_) p
    · rw [List.ofFn_succ, List.prod_cons, Function.update_self, one_mul]
      exact congrArg (z * ·) (congrArg List.prod (congrArg List.ofFn
        (funext fun j ↦ Function.update_of_ne (Fin.succ_ne_zero j) _ _)))
    · obtain ⟨l, r, hlr⟩ := ih (a ∘ Fin.succ) q; refine ⟨a 0 * l, r, fun z ↦ ?_⟩
      rw [List.ofFn_succ, List.prod_cons, Function.update_of_ne (Fin.succ_ne_zero q).symm,
        show (fun i : Fin m ↦ Function.update a q.succ z i.succ) =
          Function.update (a ∘ Fin.succ) q z from funext fun j ↦ by
          by_cases hj : j = q; · subst hj; simp
          simp [Function.comp_apply, hj, Fin.succ_inj.not.2 hj], hlr z]; simp only [mul_assoc]

private lemma list_ofFn_mul_middle {n : ℕ} {A : Type*} [Monoid A] (a : Fin (n + 2) → A)
    (p : Fin (n + 1)) (u : A) :
    (List.ofFn (Function.update a p.castSucc (a p.castSucc * u))).prod =
      (List.ofFn (Function.update a p.succ (u * a p.succ))).prod := by
  induction n with
  | zero =>
    obtain rfl : p = 0 := Fin.ext (by omega)
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    conv_rhs => rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp [mul_assoc]
  | succ m ih =>
    refine Fin.cases ?_ (fun q ↦ ?_) p
    · rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
      conv_rhs => rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
      have h10 : (1 : Fin (m + 3)) ≠ 0 := Fin.zero_lt_one.ne'
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Function.update_self,
        Function.update_of_ne h10, Function.update_of_ne h10.symm,
        show (fun i : Fin (m + 1) ↦ Function.update a 0 (a 0 * u) i.succ.succ) =
          fun i ↦ a i.succ.succ from funext fun _ ↦ Function.update_of_ne (Fin.succ_ne_zero _) _ _,
        show (fun i : Fin (m + 1) ↦ Function.update a 1 (u * a 1) i.succ.succ) =
          fun i ↦ a i.succ.succ from funext fun _ ↦
            Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; simp at this) _ _,
        mul_assoc]
    · rw [List.ofFn_succ, List.prod_cons]; conv_rhs => rw [List.ofFn_succ, List.prod_cons]
      rw [Fin.castSucc_succ, Function.update_of_ne (Fin.succ_ne_zero _).symm,
        Function.update_of_ne (Fin.succ_ne_zero _).symm]
      have hupd (idx : Fin (m + 2)) (v : A) :
          (fun i : Fin (m + 2) ↦ Function.update a idx.succ v i.succ) =
            Function.update (a ∘ Fin.succ) idx v := funext fun j ↦ by
        by_cases hj : j = idx; · subst hj; simp
        simp [Function.comp_apply, hj, Fin.succ_inj.not.2 hj]
      rw [hupd q.castSucc, hupd q.succ]; exact congrArg (a 0 * ·) (ih (a ∘ Fin.succ) q)

private def outerMod {n : ℕ} {A : Type*} [Mul A] (u v : A) (a : Fin (n + 1) → A) :
    Fin (n + 1) → A :=
  Function.update (Function.update a 0 (u * a 0)) (Fin.last n)
    (Function.update a 0 (u * a 0) (Fin.last n) * v)

private lemma list_ofFn_outerMod {n : ℕ} {A : Type*} [Monoid A] (u v : A) (a : Fin (n + 1) → A) :
    (List.ofFn (outerMod u v a)).prod = u * (List.ofFn a).prod * v := by
  induction n generalizing u with
  | zero => simp [outerMod, List.ofFn_succ, mul_assoc]
  | succ m ih =>
    have h0 : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := Fin.last_pos.ne'
    have hupd1 : Function.update (a ∘ Fin.succ) 0 (1 * (a ∘ Fin.succ) 0) = a ∘ Fin.succ :=
      Function.update_eq_self_iff.2 (one_mul _)
    have htail : (fun i : Fin (m + 1) ↦ outerMod u v a i.succ) = outerMod 1 v (a ∘ Fin.succ) :=
      funext fun j ↦ by
        by_cases hj : j = Fin.last m
        · subst hj
          rw [outerMod, outerMod, show (Fin.last m).succ = Fin.last (m + 1) from rfl,
            Function.update_self, Function.update_self, hupd1, Function.update_of_ne h0]; rfl
        · have hs : j.succ ≠ Fin.last (m + 1) := fun h ↦ hj (Fin.succ_inj.1 h)
          rw [outerMod, outerMod, hupd1, Function.update_of_ne hs, Function.update_of_ne hj,
            Function.update_of_ne (Fin.succ_ne_zero j), Function.comp_apply]
    have hcons : outerMod u v a 0 = u * a 0 := by simp [outerMod, h0.symm]
    rw [List.ofFn_succ, List.prod_cons, hcons, htail, ih 1 (a ∘ Fin.succ), one_mul]
    conv_rhs => rw [List.ofFn_succ, List.prod_cons]
    simp only [mul_assoc]; rfl

variable {k : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

/-- Operator-valued ($\mathfrak{S}_k$-valued) free cumulants $\mathcal{K}_n : \mathcal{A}^n \to
\mathbb{C}[\mathfrak{S}_k]$. -/
noncomputable def opValCumulant (S : SkProbSpace k A) : ∀ n : ℕ, (Fin n → A) → SkAlg k
  | 0, _ => 0
  | n + 1, a =>
    S.condExp (List.ofFn a).prod -
      ∑ ξ ∈ (univ : Finset (NCFin (n + 1))).erase ⊤,
        ncExtension S.incl (fun m ↦ if _ : m < n + 1 then opValCumulant S m else fun _ ↦ 0) ξ a
termination_by n => n

@[simp] theorem opValCumulant_zero (S : SkProbSpace k A) (a : Fin 0 → A) :
    opValCumulant S 0 a = 0 := by
  rw [opValCumulant]

/-- Operator-valued moment-cumulant formula:
$\mathcal{E}(a_1 \cdots a_n) = \sum_{\xi \in \mathrm{NC}(n)} \mathcal{K}_\xi(a_1, \dots, a_n)$. -/
theorem condExp_listProd_eq_sum_opValCumulant {n : ℕ} (S : SkProbSpace k A) (hn : 0 < n)
    (a : Fin n → A) :
    S.condExp (List.ofFn a).prod = ∑ ξ : NCFin n, ncExtension S.incl (opValCumulant S) ξ a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [← Finset.add_sum_erase univ _ (mem_univ (⊤ : NCFin (m + 1))),
    ncExtension_top (Nat.succ_pos m)]
  conv_rhs => arg 1; rw [opValCumulant]
  rw [Finset.sum_congr rfl fun ξ hξ ↦
    ncExtension_congr_lt S.incl _ _ (fun r _ hr ↦ dite_eq_left hr) (Or.inr (mem_erase.1 hξ).1) a,
    sub_add_cancel]

/-- Uniqueness of the operator-valued free cumulants. -/
theorem opValCumulant_unique (S : SkProbSpace k A) (K : ∀ n : ℕ, (Fin n → A) → SkAlg k)
    (hK : ∀ n : ℕ, 0 < n → ∀ a : Fin n → A,
      S.condExp (List.ofFn a).prod = ∑ ξ : NCFin n, ncExtension S.incl K ξ a) :
    ∀ n : ℕ, 0 < n → ∀ a : Fin n → A, K n a = opValCumulant S n a := by
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro hn a
  have h1 := hK n hn a; have h2 := condExp_listProd_eq_sum_opValCumulant S hn a
  rw [← Finset.add_sum_erase univ _ (mem_univ (⊤ : NCFin n)), ncExtension_top hn] at h1 h2
  rw [h1, Finset.sum_congr rfl fun ξ hξ ↦ ncExtension_congr_lt S.incl K (opValCumulant S)
    (fun m hm0 hm ↦ funext (ih m hm hm0)) (Or.inr (mem_erase.1 hξ).1) a] at h2
  exact add_right_cancel h2

@[simp] theorem opValCumulant_one (S : SkProbSpace k A) (a : Fin 1 → A) :
    opValCumulant S 1 a = S.condExp (a 0) := by
  have huniv : (univ : Finset (NCFin 1)) = {⊤} := by
    ext ξ; simp only [mem_univ, mem_singleton, true_iff]
    have hbt : (⊥ : NCFin 1) = ⊤ := NoncrossingPartition.bot_eq_top_iff_card_le_one.2 (by simp)
    exact le_antisymm le_top (hbt ▸ bot_le)
  have h := condExp_listProd_eq_sum_opValCumulant S Nat.one_pos a
  rw [huniv, sum_singleton, ncExtension_top Nat.one_pos, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_nil, mul_one] at h
  exact h.symm

/-- Second operator-valued free cumulant:
$\mathcal{K}_2(a_0, a_1) = \mathcal{E}(a_0 a_1) - \mathcal{E}(a_0) \mathcal{E}(a_1)$. -/
theorem opValCumulant_two (S : SkProbSpace k A) (a : Fin 2 → A) :
    opValCumulant S 2 a = S.condExp (a 0 * a 1) - S.condExp (a 0) * S.condExp (a 1) := by
  have huniv : (univ : Finset (NCFin 2)) = {⊥, ⊤} := by
    have hpair : (univ : Finset (Fin 2)) = {0, 1} := by ext x; fin_cases x <;> simp
    ext ξ; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    let P : Finpartition ({(0 : Fin 2), 1} : Finset (Fin 2)) := ξ.1.copy hpair
    rcases Finpartition.eq_bot_or_eq_top_of_pair P with hP | hP
    · refine Or.inl (Subtype.ext (Finpartition.eq_bot_iff_forall_card_eq_one.2 fun B hB ↦ ?_))
      have hBP : B ∈ P.parts := by rwa [Finpartition.copy_parts]
      rw [hP] at hBP; exact (Finpartition.eq_bot_iff_forall_card_eq_one.1 rfl) B hBP
    · refine Or.inr (Subtype.ext ?_)
      have htopP : {(0 : Fin 2), 1} ∈ P.parts := by
        rw [hP, Finpartition.parts_top (insert_ne_empty _ _)]; exact mem_singleton_self _
      rw [Finpartition.copy_parts, ← hpair] at htopP; exact Finpartition.eq_top_of_mem_parts htopP
  have hm := condExp_listProd_eq_sum_opValCumulant S Nat.two_pos a
  rw [huniv, Finset.sum_pair (NoncrossingPartition.bot_ne_top_of_one_lt_card (by simp)),
    ncExtension_top Nat.two_pos, ncExtension_bot_succ (n := 0),
    NoncrossingPartition.bot_eq_top_iff_card_le_one.2 (by simp), ncExtension_top Nat.one_pos,
    opValCumulant_one, Function.update_self, opValCumulant_one, S.condExp_mul_left,
    show (List.ofFn a).prod = a 0 * a 1 by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]; simp] at hm
  exact eq_sub_of_add_eq' hm.symm

/-- Adjoint symmetry $\mathcal{K}_2(a_0^* b, a_1^*) = \mathcal{K}_2(a_1 b^*, a_0)^*$. -/
theorem opValCumulant_two_star (S : SkProbSpace k A) (a₀ a₁ : A) (b : SkAlg k) :
    opValCumulant S 2 ![star a₀ * S.incl b, star a₁] =
      star (opValCumulant S 2 ![a₁ * S.incl (star b), a₀]) := by
  rw [opValCumulant_two, opValCumulant_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_sub, star_mul, S.condExp_mul_right,
    ← S.condExp_star, ← map_star S.incl, star_star, mul_assoc]

/-- Joint bimodule multilinearity of `opValCumulant S n` and all `ncExtension S.incl
(opValCumulant S) ξ`. -/
theorem isBimoduleMultilinear_all (S : SkProbSpace k A) :
    ∀ n : ℕ, 0 < n → IsBimoduleMultilinear S.incl (opValCumulant S n) ∧
      ∀ ξ : NCFin n, IsBimoduleMultilinear S.incl (ncExtension S.incl (opValCumulant S) ξ) := by
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hbelow_ext {ξ : NCFin (m + 1)} (hξ : ξ ≠ ⊤) :
      IsBimoduleMultilinear S.incl (ncExtension S.incl (opValCumulant S) ξ) := by
    have hm_pos : 0 < (ncFirstBlock (Nat.succ_pos m) ξ).card :=
      Finset.card_pos.2 (ξ.1.nonempty_of_mem_parts (ncFirstBlock_mem _ ξ))
    have hm_lt : m + 1 - (ncFirstBlock (Nat.succ_pos m) ξ).card < m + 1 :=
      Nat.sub_lt (Nat.succ_pos m) hm_pos
    have hmn : (ncFirstBlock (Nat.succ_pos m) ξ).card < m + 1 := lt_of_le_of_ne
      ((ncFirstBlock (Nat.succ_pos m) ξ).card_le_univ.trans_eq (Fintype.card_fin _))
      ((ncFirstBlock_card_eq_iff (Nat.succ_pos m) ξ).not.2 hξ)
    exact isBimoduleMultilinear_ncExtension_step S.incl (opValCumulant S) hξ
      (fun r hr0 hr ↦ (ih r hr hr0).1) ((ih _ hm_lt (by omega)).2 _)
  have hK_eq (a : Fin (m + 1) → A) : opValCumulant S (m + 1) a =
      S.condExp (List.ofFn a).prod -
        ∑ ξ ∈ (univ : Finset (NCFin (m + 1))).erase ⊤,
          ncExtension S.incl (opValCumulant S) ξ a := by
    have h := condExp_listProd_eq_sum_opValCumulant S (Nat.succ_pos m) a
    rw [← Finset.add_sum_erase univ _ (mem_univ (⊤ : NCFin (m + 1))),
      ncExtension_top (Nat.succ_pos m)] at h
    exact eq_sub_of_add_eq h.symm
  have hK : IsBimoduleMultilinear S.incl (opValCumulant S (m + 1)) := by
    refine ⟨fun a p x y ↦ ?_, fun a p z x ↦ ?_, fun a p q hpq b ↦ ?_, fun _ a b b' ↦ ?_⟩
    · obtain ⟨l, r, hlr⟩ := list_ofFn_prod_update a p
      rw [hK_eq, hK_eq, hK_eq, hlr, hlr, hlr, mul_add, add_mul, map_add,
        Finset.sum_congr rfl fun ξ hξ ↦ (hbelow_ext (mem_erase.1 hξ).1).1 a p x y,
        Finset.sum_add_distrib]; abel
    · obtain ⟨l, r, hlr⟩ := list_ofFn_prod_update a p
      rw [hK_eq, hK_eq, hlr, hlr, mul_smul_comm, smul_mul_assoc, S.condExp.map_smul,
        Finset.sum_congr rfl fun ξ hξ ↦ (hbelow_ext (mem_erase.1 hξ).1).2.1 a p z x,
        ← Finset.smul_sum, smul_sub]
    · rw [hK_eq, hK_eq]; congr 1
      · rcases m with _ | m'; · omega
        let r : Fin (m' + 1) := ⟨p.val, by omega⟩
        rw [show p = r.castSucc from rfl,
          show q = r.succ from Fin.ext (by change q.val = p.val + 1; omega), list_ofFn_mul_middle]
      · exact Finset.sum_congr rfl fun ξ hξ ↦ (hbelow_ext (mem_erase.1 hξ).1).2.2.1 a p q hpq b
    · have hout : Function.update (Function.update a ⟨0, Nat.succ_pos m⟩
            (S.incl b * a ⟨0, Nat.succ_pos m⟩))
            ⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩
            (Function.update a ⟨0, Nat.succ_pos m⟩ (S.incl b * a ⟨0, Nat.succ_pos m⟩)
              ⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩ * S.incl b') =
          outerMod (S.incl b) (S.incl b') a := rfl
      rw [hK_eq, hK_eq, hout, list_ofFn_outerMod, S.bimodule, ← hout,
        show (∑ ξ ∈ (univ : Finset (NCFin (m + 1))).erase ⊤,
          ncExtension S.incl (opValCumulant S) ξ _) =
          b * (∑ ξ ∈ (univ : Finset (NCFin (m + 1))).erase ⊤,
            ncExtension S.incl (opValCumulant S) ξ a) * b' by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun ξ hξ ↦
            (hbelow_ext (mem_erase.1 hξ).1).2.2.2 (Nat.succ_pos m) a b b',
        mul_sub, sub_mul]
  refine ⟨hK, fun ξ ↦ ?_⟩
  by_cases hξ : ξ = ⊤
  · subst hξ; rwa [show ncExtension S.incl (opValCumulant S) (⊤ : NCFin (m + 1)) =
      opValCumulant S (m + 1) from funext (ncExtension_top (Nat.succ_pos m) S.incl _)]
  · exact hbelow_ext hξ

/-- Additivity of `opValCumulant` in each argument. -/
@[simp] theorem opValCumulant_update_add {n : ℕ} (S : SkProbSpace k A) (a : Fin n → A)
    (p : Fin n) (x y : A) :
    opValCumulant S n (Function.update a p (x + y)) =
      opValCumulant S n (Function.update a p x) + opValCumulant S n (Function.update a p y) := by
  rcases eq_or_ne n 0 with rfl | hn; exacts [p.elim0,
    (isBimoduleMultilinear_all S n (Nat.pos_of_ne_zero hn)).1.1 a p x y]

/-- $\mathbb{C}$-homogeneity of `opValCumulant` in each argument. -/
@[simp] theorem opValCumulant_update_smul {n : ℕ} (S : SkProbSpace k A) (a : Fin n → A)
    (p : Fin n) (z : ℂ) (x : A) :
    opValCumulant S n (Function.update a p (z • x)) =
      z • opValCumulant S n (Function.update a p x) := by
  rcases eq_or_ne n 0 with rfl | hn; exacts [p.elim0,
    (isBimoduleMultilinear_all S n (Nat.pos_of_ne_zero hn)).1.2.1 a p z x]

/-- Vanishing of `opValCumulant` whenever any entry is $0$. -/
theorem opValCumulant_eq_zero_of_apply_eq_zero {n : ℕ} (S : SkProbSpace k A) {a : Fin n → A}
    {p : Fin n} (hp : a p = 0) : opValCumulant S n a = 0 := by
  have h := opValCumulant_update_smul S a p 0 0
  have hupd : Function.update a p 0 = a := Function.update_eq_self_iff.2 hp.symm
  simpa [hupd] using h

/-- Middle $\mathbb{C}[\mathfrak{S}_k]$-bimodule balanced law of `opValCumulant`. -/
theorem opValCumulant_mul_middle {n : ℕ} (S : SkProbSpace k A) (a : Fin (n + 2) → A)
    (p : Fin (n + 1)) (b : SkAlg k) :
    opValCumulant S (n + 2) (Function.update a p.castSucc (a p.castSucc * S.incl b)) =
      opValCumulant S (n + 2) (Function.update a p.succ (S.incl b * a p.succ)) :=
  (isBimoduleMultilinear_all S (n + 2) (by omega)).1.2.2.1 a p.castSucc p.succ rfl b

/-- Outer $\mathbb{C}[\mathfrak{S}_k]$-bimodule linearity of `opValCumulant`. -/
theorem opValCumulant_mul_outer {n : ℕ} (S : SkProbSpace k A) (a : Fin (n + 1) → A)
    (b b' : SkAlg k) :
    opValCumulant S (n + 1)
        (Function.update (Function.update a 0 (S.incl b * a 0)) (Fin.last n)
          (Function.update a 0 (S.incl b * a 0) (Fin.last n) * S.incl b')) =
      b * opValCumulant S (n + 1) a * b' :=
  (isBimoduleMultilinear_all S (n + 1) (Nat.succ_pos n)).1.2.2.2 (Nat.succ_pos n) a b b'

/-- Additivity of $\mathcal{K}_\xi$ in each argument. -/
@[simp] theorem ncExtension_opValCumulant_update_add {n : ℕ} (S : SkProbSpace k A) (ξ : NCFin n)
    (a : Fin n → A) (p : Fin n) (x y : A) :
    ncExtension S.incl (opValCumulant S) ξ (Function.update a p (x + y)) =
      ncExtension S.incl (opValCumulant S) ξ (Function.update a p x) +
        ncExtension S.incl (opValCumulant S) ξ (Function.update a p y) := by
  rcases eq_or_ne n 0 with rfl | hn; exacts [p.elim0,
    ((isBimoduleMultilinear_all S n (Nat.pos_of_ne_zero hn)).2 ξ).1 a p x y]

/-- $\mathbb{C}$-homogeneity of $\mathcal{K}_\xi$ in each argument. -/
@[simp] theorem ncExtension_opValCumulant_update_smul {n : ℕ} (S : SkProbSpace k A) (ξ : NCFin n)
    (a : Fin n → A) (p : Fin n) (z : ℂ) (x : A) :
    ncExtension S.incl (opValCumulant S) ξ (Function.update a p (z • x)) =
      z • ncExtension S.incl (opValCumulant S) ξ (Function.update a p x) := by
  rcases eq_or_ne n 0 with rfl | hn; exacts [p.elim0,
    ((isBimoduleMultilinear_all S n (Nat.pos_of_ne_zero hn)).2 ξ).2.1 a p z x]

/-- Middle $\mathbb{C}[\mathfrak{S}_k]$-bimodule balanced law of $\mathcal{K}_\xi$. -/
theorem ncExtension_opValCumulant_mul_middle {n : ℕ} (S : SkProbSpace k A) (ξ : NCFin (n + 2))
    (a : Fin (n + 2) → A) (p : Fin (n + 1)) (b : SkAlg k) :
    ncExtension S.incl (opValCumulant S) ξ
        (Function.update a p.castSucc (a p.castSucc * S.incl b)) =
      ncExtension S.incl (opValCumulant S) ξ
        (Function.update a p.succ (S.incl b * a p.succ)) :=
  ((isBimoduleMultilinear_all S (n + 2) (by omega)).2 ξ).2.2.1 a p.castSucc p.succ rfl b

/-- Outer $\mathbb{C}[\mathfrak{S}_k]$-bimodule linearity of $\mathcal{K}_\xi$. -/
theorem ncExtension_opValCumulant_mul_outer {n : ℕ} (S : SkProbSpace k A) (ξ : NCFin (n + 1))
    (a : Fin (n + 1) → A) (b b' : SkAlg k) :
    ncExtension S.incl (opValCumulant S) ξ
        (Function.update (Function.update a 0 (S.incl b * a 0)) (Fin.last n)
          (Function.update a 0 (S.incl b * a 0) (Fin.last n) * S.incl b')) =
      b * ncExtension S.incl (opValCumulant S) ξ a * b' :=
  ((isBimoduleMultilinear_all S (n + 1) (Nat.succ_pos n)).2 ξ).2.2.2 (Nat.succ_pos n) a b b'

end OpValCumulants

end Papers.arxiv_2307_11439
