module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_11439.NcPartitionAux
public import TauCeti.Order.Partition.Pairing

/-!
# Properties of the Noncrossing Extension $\mathcal{M}_\xi$

Key recursive and algebraic identities for the operator-valued noncrossing multiplicative extension
`ncExtension`: unfolding on $\bot$, scalar-valued factorization, pairing
contraction recursion for noncrossing pair partitions, and $\mathbb{C}[\mathfrak{S}_k]$-bimodule
multilinearity.

## Main declarations

- `ncExtension_bot_succ`: unfolding on $\bot \in \mathrm{NC}(n+2)$.
- `ncExtension_update_smul`: $\mathbb{C}$-homogeneity in each entry.
- `ncExtension_eq_prod_of_scalar`: scalar factorization.
- `exists_min_adjacent_pair_and_ncExtension_isPairing`: contraction of the leftmost adjacent pair
  block in $\mathrm{NC}_2(m+4)$.
- `IsBimoduleMultilinear`, `isBimoduleMultilinear_ncExtension_step`: inductive bimodule
  multilinearity along `ncFirstReduce`.

## Source correspondence

Formalizes Definition-Proposition `\label{NotationNC}`, Remark `\label{TrivialFacto}`, and the
bimodule-linearity step of Definition-Proposition `\label{Def:Cumulants}` of `arXiv:2307.11439v1`.

## Formalization Notes

None.
-/

public section

open Finset TauCeti

namespace Papers.arxiv_2307_11439

local notation3 "SkAlg " k:arg => MonoidAlgebra ℂ (Equiv.Perm (Fin k))
local notation3 "NCFin " n:arg => NoncrossingPartition (univ : Finset (Fin n))

section NcExtensionProps

open scoped SkGroupAlgStar

variable {k : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]

/-- Unfolding recursion for `ncExtension` on the discrete partition $\bot \in \mathrm{NC}(n+2)$. -/
theorem ncExtension_bot_succ {n : ℕ} (incl : SkAlg k →⋆ₐ[ℂ] A)
    (M : ∀ m : ℕ, (Fin m → A) → SkAlg k) (a : Fin (n + 2) → A) :
    ncExtension incl M (⊥ : NCFin (n + 2)) a =
      ncExtension incl M (⊥ : NCFin (n + 1))
        (Function.update (a ∘ Fin.succ) 0 (incl (M 1 (fun _ ↦ a 0)) * a 1)) := by
  have hne : (⊥ : NCFin (n + 2)) ≠ ⊤ :=
    NoncrossingPartition.bot_ne_top_of_one_lt_card (by simp)
  rw [ncExtension_eq_stepWord incl M hne, ncStepWord_def]; dsimp only
  have hBcard : (ncFirstBlock (Nat.succ_pos (n + 1)) ⊥).card = 1 := by
    rw [ncFirstBlock_bot, card_singleton]
  have hstart : (ncFirstStart (Nat.succ_pos (n + 1)) ⊥).val = 0 := by
    rw [ncFirstStart_bot]; rfl
  have hlen : n + 2 - (ncFirstBlock (Nat.succ_pos (n + 1)) ⊥).card = n + 1 := by omega
  have hb : M (ncFirstBlock (Nat.succ_pos (n + 1)) ⊥).card
      (a ∘ ncBlockEmb (ncFirstStart (Nat.succ_pos (n + 1)) ⊥).val _
        (ncFirstBlock_add_le (Nat.succ_pos (n + 1)) ⊥)) = M 1 (fun _ ↦ a 0) :=
    congrArg_M_cast M hBcard fun t ↦
      congrArg a (Fin.ext (by rw [ncBlockEmb_val, hstart, show t.val = 0 by omega]; rfl))
  have heval (r : Fin (n + 2 - (ncFirstBlock (Nat.succ_pos (n + 1)) ⊥).card)) :
      ncSkipEmb (ncFirstBlock_add_le (Nat.succ_pos (n + 1)) ⊥) r = ⟨r.val + 1, by omega⟩ :=
    Fin.ext (by
      change (ncSkipEmb (ncFirstBlock_add_le (Nat.succ_pos (n + 1)) ⊥) r).val = r.val + 1
      rw [ncSkipEmb_val, ite_eq_right (by omega : ¬ r.val < _)]; omega)
  rw [ite_eq_right (by omega : ¬ 0 < (ncFirstStart (Nat.succ_pos (n + 1)) ⊥).val)]
  refine ncExtension_cast incl M hlen (fun C ↦ ?_) fun j ↦ ?_
  · rw [ncFirstReduce_bot, NoncrossingPartition.coe_bot, NoncrossingPartition.coe_bot]
    simp only [Finpartition.mem_bot_iff, mem_univ, true_and]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨Fin.cast hlen x, by rw [← hx, Finset.image_singleton]⟩,
      fun ⟨y, hy⟩ ↦ ⟨Fin.cast hlen.symm y, Finset.image_injective (Fin.cast_injective hlen)
        (by rw [Finset.image_singleton]; exact hy)⟩⟩
  · have hstep0 : (ncStepIdx hne).val = 0 := by rw [ncStepIdx_val, hstart]
    by_cases hj : j = 0
    · subst hj
      have hidx : Fin.cast hlen.symm (0 : Fin (n + 1)) = ncStepIdx hne :=
        Fin.ext (by rw [Fin.val_cast, hstep0]; rfl)
      rw [hidx, Function.update_self, Function.update_self, hb, heval]
      exact congrArg (incl (M 1 fun _ ↦ a 0) * a ·)
        (Fin.ext (by change (ncStepIdx hne).val + 1 = 1; omega))
    · have hj0 : Fin.cast hlen.symm j ≠ ncStepIdx hne := fun h ↦
        hj (Fin.ext (by have hv := congrArg Fin.val h; rw [Fin.val_cast, hstep0] at hv; exact hv))
      rw [Function.update_of_ne hj0, Function.update_of_ne hj, Function.comp_apply,
        Function.comp_apply, heval]; exact congrArg a (Fin.ext (by simp))

/-- $\mathbb{C}$-homogeneity of `ncExtension` in an updated entry when `M` is
$\mathbb{C}$-homogeneous. -/
theorem ncExtension_update_smul (incl : SkAlg k →⋆ₐ[ℂ] A)
    (M : ∀ m : ℕ, (Fin m → A) → SkAlg k)
    (hsmul : ∀ m (w : Fin m → A) (p : Fin m) (z : ℂ) (x : A),
      M m (Function.update w p (z • x)) = z • M m (Function.update w p x)) :
    ∀ {n : ℕ} (ξ : NCFin n) (a : Fin n → A) (p : Fin n) (z : ℂ) (x : A),
      ncExtension incl M ξ (Function.update a p (z • x)) =
        z • ncExtension incl M ξ (Function.update a p x) := by
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro ξ a p z x; rcases n with _ | n; · exact p.elim0
  by_cases hξ : ξ = ⊤
  · subst hξ; rw [ncExtension_top (Nat.succ_pos n), ncExtension_top (Nat.succ_pos n), hsmul]
  rw [ncExtension_eq_stepWord incl M hξ, ncExtension_eq_stepWord incl M hξ]
  have hm_lt : n + 1 - (ncFirstBlock (Nat.succ_pos n) ξ).card < n + 1 :=
    Nat.sub_lt (Nat.succ_pos n)
      (Finset.card_pos.2 (ξ.1.nonempty_of_mem_parts (ncFirstBlock_mem _ ξ)))
  by_cases hpB : p ∈ ncFirstBlock (Nat.succ_pos n) ξ
  · have hbnd := ((ncFirstBlock_bounds (Nat.succ_pos n) ξ).2 p).1 hpB
    rw [ncStepWord_update_in incl M hξ hbnd, ncStepWord_update_in incl M hξ hbnd]; dsimp only
    rw [hsmul, map_smul]
    by_cases hi : 0 < (ncFirstStart (Nat.succ_pos n) ξ).val
    · rw [ite_eq_left hi, ite_eq_left hi, mul_smul_comm]; exact ih _ hm_lt _ _ _ _ _
    · rw [ite_eq_right hi, ite_eq_right hi, smul_mul_assoc]; exact ih _ hm_lt _ _ _ _ _
  · have hp_out : p.val < (ncFirstStart (Nat.succ_pos n) ξ).val ∨
        (ncFirstStart (Nat.succ_pos n) ξ).val + (ncFirstBlock (Nat.succ_pos n) ξ).card ≤
          p.val := by
      have hiff := (ncFirstBlock_bounds (Nat.succ_pos n) ξ).2 p
      by_cases h1 : p.val < (ncFirstStart (Nat.succ_pos n) ξ).val
      · exact Or.inl h1
      · exact Or.inr (by by_contra h2; exact hpB (hiff.2 ⟨by omega, by omega⟩))
    obtain ⟨q, hqp⟩ := (mem_range_ncSkipEmb_iff (ncFirstBlock_add_le (Nat.succ_pos n) ξ) p).2
      hp_out
    rw [ncStepWord_update_out incl M hξ hqp hp_out, ncStepWord_update_out incl M hξ hqp hp_out]
    dsimp only
    by_cases hqi : q = ncStepIdx hξ
    · rw [ite_eq_left hqi, ite_eq_left hqi]
      by_cases hi : 0 < (ncFirstStart (Nat.succ_pos n) ξ).val
      · rw [ite_eq_left hi, ite_eq_left hi, smul_mul_assoc]; exact ih _ hm_lt _ _ _ _ _
      · rw [ite_eq_right hi, ite_eq_right hi, mul_smul_comm]; exact ih _ hm_lt _ _ _ _ _
    · rw [ite_eq_right hqi, ite_eq_right hqi]; exact ih _ hm_lt _ _ _ _ _

/-- Trivial factorization: if `M` is $\mathbb{C}$-homogeneous and takes
scalar values `c B • 1` on every block `B` of $\xi$, then
$\mathcal{M}_\xi(a) = (\prod_{B \in \xi} c(B))\, 1$. -/
theorem ncExtension_eq_prod_of_scalar {n : ℕ} (incl : SkAlg k →⋆ₐ[ℂ] A)
    (M : ∀ m : ℕ, (Fin m → A) → SkAlg k)
    (hsmul : ∀ m (w : Fin m → A) (p : Fin m) (z : ℂ) (x : A),
      M m (Function.update w p (z • x)) = z • M m (Function.update w p x))
    (ξ : NCFin n) (a : Fin n → A) (c : Finset (Fin n) → ℂ)
    (hc : ∀ B ∈ ξ.1.parts, M B.card (a ∘ B.orderEmbOfFin rfl) = c B • 1) :
    ncExtension incl M ξ a = (∏ B ∈ ξ.1.parts, c B) • 1 := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  rcases n with _ | n
  · rw [ncExtension_zero, Finpartition.parts_eq_empty_iff.2 (by simp), prod_empty, one_smul]
  by_cases hξ : ξ = ⊤
  · subst hξ
    have htop := Finpartition.parts_top (univ_nonempty (α := Fin (n + 1))).ne_empty
    rw [ncExtension_top (Nat.succ_pos n), NoncrossingPartition.coe_top, htop, prod_singleton]
    have hcard : (univ : Finset (Fin (n + 1))).card = n + 1 :=
      card_univ.trans (Fintype.card_fin _)
    have hemb : ⇑(Fin.castOrderIso hcard) =
        ⇑((univ : Finset (Fin (n + 1))).orderEmbOfFin rfl) :=
      orderEmbOfFin_unique rfl (fun _ ↦ mem_univ _) (Fin.castOrderIso hcard).strictMono
    rw [← hc univ (htop ▸ mem_singleton_self _)]
    exact congrArg_M_cast M hcard.symm fun t ↦ by
      simp only [Function.comp_apply, ← hemb, Fin.castOrderIso_apply, Fin.cast_cast,
        Fin.cast_eq_self]
  · rw [ncExtension_eq_stepWord incl M hξ]
    set B := ncFirstBlock (Nat.succ_pos n) ξ
    set e := ncSkipEmb (ncFirstBlock_add_le (Nat.succ_pos n) ξ)
    have hm_lt : n + 1 - B.card < n + 1 := Nat.sub_lt (Nat.succ_pos n)
      (Finset.card_pos.2 (ξ.1.nonempty_of_mem_parts (ncFirstBlock_mem _ ξ)))
    have hbVal : M B.card (a ∘ ncBlockEmb (ncFirstStart (Nat.succ_pos n) ξ).val B.card
        (ncFirstBlock_add_le (Nat.succ_pos n) ξ)) = c B • 1 := by
      rw [ncBlockEmb_eq_orderEmbOfFin (Nat.succ_pos n) ξ]; exact hc B (ncFirstBlock_mem _ ξ)
    have hsw : ncStepWord incl M hξ a =
        Function.update (a ∘ e) (ncStepIdx hξ) (c B • a (e (ncStepIdx hξ))) := by
      rw [ncStepWord_def]; dsimp only
      change (if 0 < (ncFirstStart (Nat.succ_pos n) ξ).val then
          Function.update (a ∘ e) (ncStepIdx hξ) (a (e (ncStepIdx hξ)) * incl (M B.card _))
        else Function.update (a ∘ e) (ncStepIdx hξ)
          (incl (M B.card _) * a (e (ncStepIdx hξ)))) = _
      rw [hbVal, map_smul, map_one]; split_ifs <;> simp
    rw [hsw, ncExtension_update_smul incl M hsmul,
      show Function.update (a ∘ e) (ncStepIdx hξ) (a (e (ncStepIdx hξ))) = a ∘ e from
        Function.update_eq_self_iff.2 rfl,
      ih _ hm_lt (ncFirstReduce (Nat.succ_pos n) ξ) (a ∘ e) (fun C' ↦ c (C'.image e))
        fun C' hC' ↦ ?_,
      smul_smul]
    · congr 1
      rw [← Finset.prod_image (f := c) (g := Finset.image e)
        (fun _ _ _ _ h ↦ Finset.image_injective e.injective h),
        ncFirstReduce_parts_image (Nat.succ_pos n) ξ,
        Finset.mul_prod_erase _ _ (ncFirstBlock_mem (Nat.succ_pos n) ξ)]
    · have hCimg := (mem_erase.1 ((mem_parts_ncFirstReduce_iff (Nat.succ_pos n) ξ).1 hC')).2
      have hCcard : (C'.image e).card = C'.card := Finset.card_image_of_injective C' e.injective
      have hcomp :
          (fun t : Fin (C'.image e).card ↦ e (C'.orderEmbOfFin rfl (Fin.cast hCcard t))) =
            ⇑((C'.image e).orderEmbOfFin rfl) :=
        orderEmbOfFin_unique rfl (fun _ ↦ mem_image_of_mem e (orderEmbOfFin_mem C' rfl _))
          fun _ _ h ↦ e.strictMono
            ((C'.orderEmbOfFin rfl).strictMono ((Fin.cast_lt_cast hCcard).2 h))
      rw [← hc (C'.image e) hCimg]
      exact congrArg_M_cast M hCcard.symm fun t ↦ by
        simp only [Function.comp_apply, ← hcomp, Fin.cast_cast, Fin.cast_eq_self]

/-- Pairing contraction recursion for `ncExtension`: for any noncrossing
pairing $\xi \in \mathrm{NC}_2(m + 4)$, there is a minimal index $i$ with $\{i, i+1\} \in \xi$,
and `ncExtension` contracts $(a_i, a_{i+1})$ via $\mathcal{M}_2(a_i, a_{i+1})$ into the reduced
noncrossing pairing $\xi' \in \mathrm{NC}_2(m + 2)$. -/
theorem exists_min_adjacent_pair_and_ncExtension_isPairing {m : ℕ} (incl : SkAlg k →⋆ₐ[ℂ] A)
    (M : ∀ d : ℕ, (Fin d → A) → SkAlg k) {ξ : NCFin (m + 4)} (hpair : ξ.1.IsPairing) :
    ∃ (i : ℕ) (hi : i + 1 < m + 4) (ξ' : NCFin (m + 2)),
      ({⟨i, by omega⟩, ⟨i + 1, hi⟩} : Finset (Fin (m + 4))) ∈ ξ.1.parts ∧
      (∀ j : ℕ, (hj : j + 1 < m + 4) →
        ({⟨j, by omega⟩, ⟨j + 1, hj⟩} : Finset (Fin (m + 4))) ∈ ξ.1.parts → i ≤ j) ∧
      ξ'.1.IsPairing ∧
      (∀ x y : Fin (m + 2),
        let f : Fin (m + 2) → Fin (m + 4) := fun r ↦
          if r.val < i then ⟨r.val, by omega⟩ else ⟨r.val + 2, by omega⟩
        y ∈ ξ'.1.part x ↔ f y ∈ ξ.1.part (f x)) ∧
      ∀ a : Fin (m + 4) → A,
        let f : Fin (m + 2) → Fin (m + 4) := fun r ↦
          if r.val < i then ⟨r.val, by omega⟩ else ⟨r.val + 2, by omega⟩
        let bVal := M 2 ![a ⟨i, by omega⟩, a ⟨i + 1, hi⟩]
        ncExtension incl M ξ a = ncExtension incl M ξ'
          (if 0 < i then
            Function.update (a ∘ f) ⟨i - 1, by omega⟩ (a ⟨i - 1, by omega⟩ * incl bVal)
          else Function.update (a ∘ f) ⟨0, by omega⟩ (incl bVal * a ⟨2, by omega⟩)) := by
  have hn : 0 < m + 4 := by omega
  set s := ncFirstStart hn ξ; set B := ncFirstBlock hn ξ
  have hBmem : B ∈ ξ.1.parts := ncFirstBlock_mem hn ξ
  have hBcard : B.card = 2 := Finpartition.isPairing_iff.1 hpair B hBmem
  have hbnd := ncFirstBlock_bounds hn ξ
  have hs_le : s.val + 2 ≤ m + 4 := by have h1 : s.val + B.card ≤ m + 4 := hbnd.1; omega
  have hi : s.val + 1 < m + 4 := by omega
  have hB_eq : B = {⟨s.val, by omega⟩, ⟨s.val + 1, hi⟩} := by
    ext z; rw [hbnd.2 z, hBcard]; simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega
  have hlen : m + 4 - B.card = m + 2 := by omega
  have hξ_ne : ξ ≠ ⊤ := fun h ↦ by
    have h1 : B.card = m + 4 := (ncFirstBlock_card_eq_iff hn ξ).2 h; omega
  have hemb_img : (univ : Finset (Fin (m + 2))).image (Fin.castOrderIso hlen.symm) = univ := by
    ext x; simp only [mem_image, mem_univ, true_and, iff_true]; exact ⟨Fin.cast hlen x, by simp⟩
  let ξ' : NCFin (m + 2) := NoncrossingPartition.comap
    ((Fin.castOrderIso hlen.symm).strictMono.monotone.monotoneOn _)
    ⟨(ncFirstReduce hn ξ).1.copy hemb_img.symm,
      Finpartition.isNoncrossing_iff.2 fun C₁ h₁ C₂ h₂ ↦ by
        rw [Finpartition.copy_parts] at h₁ h₂
        exact Finpartition.isNoncrossing_iff.1 (ncFirstReduce hn ξ).2 C₁ h₁ C₂ h₂⟩
  have hparts_ξ' (C : Finset (Fin (m + 4 - B.card))) :
      C ∈ (ncFirstReduce hn ξ).1.parts ↔ C.image (Fin.cast hlen) ∈ ξ'.1.parts := by
    rw [NoncrossingPartition.coe_comap, Finpartition.parts_comap, Finpartition.copy_parts]
    refine ⟨fun hC ↦ mem_image.2 ⟨C, hC, ?_⟩, fun h ↦ ?_⟩
    · ext x; simp only [mem_filter, mem_univ, true_and, mem_image, Fin.castOrderIso_apply]
      exact ⟨fun hx ↦ ⟨Fin.cast hlen.symm x, hx, by simp⟩, fun ⟨y, hy, hyx⟩ ↦ by
        rwa [show Fin.cast hlen.symm x = y from
          Fin.ext (by simpa using (congrArg Fin.val hyx).symm)]⟩
    · obtain ⟨D, hD, hDC⟩ := mem_image.1 h
      exact (show D = C by
        ext x; have hx := Finset.ext_iff.1 hDC (Fin.cast hlen x); simpa using hx) ▸ hD
  have hf_eq (r : Fin (m + 2)) :
      (if r.val < s.val then (⟨r.val, by omega⟩ : Fin (m + 4)) else ⟨r.val + 2, by omega⟩) =
        ncSkipEmb (ncFirstBlock_add_le hn ξ) (Fin.cast hlen.symm r) :=
    Fin.ext (by
      rw [ncSkipEmb_val]; change (if r.val < s.val then (⟨r.val, by omega⟩ : Fin (m + 4))
        else ⟨r.val + 2, by omega⟩).val = _
      have hv : (Fin.cast hlen.symm r).val = r.val := rfl
      have hs' : (ncFirstStart hn ξ).val = s.val := rfl
      have hBc : (ncFirstBlock hn ξ).card = 2 := hBcard
      rw [hv, hs', hBc]; split_ifs <;> rfl)
  refine ⟨s.val, hi, ξ', hB_eq ▸ hBmem, fun j hj hBj ↦ ?_, ?_, fun x y ↦ ?_, fun a ↦ ?_⟩
  · classical
    change s.val ≤ (⟨j, by omega⟩ : Fin (m + 4)).val
    rw [← Fin.le_def]; dsimp only [s]; rw [ncFirstStart_def]
    refine Finset.min'_le (ncIntervalStarts ξ) ⟨j, by omega⟩ ?_
    rw [mem_ncIntervalStarts_iff, ξ.1.part_eq_of_mem hBj (mem_insert_self _ _),
      isNcIntervalBlock_iff]
    refine ⟨fun x hx ↦ ?_, fun x hx y hy z hxz hzy ↦ ?_⟩
    · simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [Fin.le_def]
    · simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp [Fin.lt_def] at hxz hzy <;> omega
  · rw [Finpartition.isPairing_iff]; intro C hC
    have hpre : C.image (Fin.cast hlen.symm) ∈ (ncFirstReduce hn ξ).1.parts := (hparts_ξ' _).2
      (by rwa [show (C.image (Fin.cast hlen.symm)).image (Fin.cast hlen) = C by ext x; simp])
    have hc2 := Finpartition.isPairing_iff.1 hpair _
      (mem_erase.1 ((mem_parts_ncFirstReduce_iff hn ξ).1 hpre)).2
    rwa [Finset.card_image_of_injective _ (ncSkipEmb _).injective,
      Finset.card_image_of_injective _ (Fin.cast_injective hlen.symm)] at hc2
  · dsimp only; rw [hf_eq x, hf_eq y]
    set rx := Fin.cast hlen.symm x; set ry := Fin.cast hlen.symm y
    have hpart_x : (ncFirstReduce hn ξ).1.part rx ∈ (ncFirstReduce hn ξ).1.parts :=
      (ncFirstReduce hn ξ).1.part_mem.2 (mem_univ rx)
    have hP'_part : ξ'.1.part x = ((ncFirstReduce hn ξ).1.part rx).image (Fin.cast hlen) :=
      ξ'.1.part_eq_of_mem ((hparts_ξ' _).1 hpart_x)
        (mem_image.2 ⟨rx, (ncFirstReduce hn ξ).1.mem_part_self.2 (mem_univ rx), by simp [rx]⟩)
    have hξ_part : ξ.1.part (ncSkipEmb (ncFirstBlock_add_le hn ξ) rx) =
        ((ncFirstReduce hn ξ).1.part rx).image (ncSkipEmb (ncFirstBlock_add_le hn ξ)) :=
      ξ.1.part_eq_of_mem (mem_erase.1 ((mem_parts_ncFirstReduce_iff hn ξ).1 hpart_x)).2
        (mem_image_of_mem _ ((ncFirstReduce hn ξ).1.mem_part_self.2 (mem_univ rx)))
    rw [hP'_part, hξ_part, mem_image, mem_image]
    refine ⟨fun ⟨z, hz, hzy⟩ ↦ ⟨z, hz, congrArg (ncSkipEmb _) (Fin.ext (by
        have := congrArg Fin.val hzy; simpa [ry] using this))⟩,
      fun ⟨z, hz, hzy⟩ ↦ ⟨z, hz, by have := (ncSkipEmb _).injective hzy; subst this; simp [ry]⟩⟩
  · dsimp only; rw [ncExtension_eq_stepWord incl M hξ_ne]
    have hbVal : M B.card (a ∘ ncBlockEmb s.val B.card (ncFirstBlock_add_le hn ξ)) =
        M 2 ![a ⟨s.val, by omega⟩, a ⟨s.val + 1, hi⟩] :=
      congrArg_M_cast M hBcard fun t ↦ by
        rcases Fin.exists_fin_two.1 ⟨Fin.cast hBcard t, rfl⟩ with ht | ht
        · rw [ht]; exact congrArg a (Fin.ext (by
            rw [ncBlockEmb_val, show t.val = 0 from congrArg Fin.val ht, add_zero]))
        · rw [ht]; exact congrArg a (Fin.ext (by
            rw [ncBlockEmb_val, show t.val = 1 from congrArg Fin.val ht]))
    refine ncExtension_cast incl M hlen hparts_ξ' fun j ↦ ?_
    by_cases hs0 : 0 < s.val
    · rw [ite_eq_left hs0]
      by_cases hj : j = ⟨s.val - 1, by omega⟩
      · subst hj
        have hidx : Fin.cast hlen.symm (⟨s.val - 1, by omega⟩ : Fin (m + 2)) =
            ncStepIdx hξ_ne := Fin.ext (by rw [Fin.val_cast, ncStepIdx_val])
        rw [hidx, ncStepWord_apply_idx, ite_eq_left hs0, Function.update_self, hbVal, ← hidx,
          ← hf_eq]
        exact congrArg (· * _) (congrArg a (Fin.ext (by
          change (if s.val - 1 < s.val then (⟨s.val - 1, by omega⟩ : Fin (m + 4)) else _).val = _
          rw [ite_eq_left (by omega)])))
      · have hj' : Fin.cast hlen.symm j ≠ ncStepIdx hξ_ne := fun h ↦ hj (Fin.ext (by
          have hv := congrArg Fin.val h; rw [Fin.val_cast, ncStepIdx_val] at hv; exact hv))
        rw [ncStepWord_apply_of_ne incl M hξ_ne a hj', Function.update_of_ne hj, ← hf_eq,
          Function.comp_apply]
    · rw [ite_eq_right hs0]
      by_cases hj : j = ⟨0, by omega⟩
      · subst hj
        have hidx : Fin.cast hlen.symm (⟨0, by omega⟩ : Fin (m + 2)) = ncStepIdx hξ_ne :=
          Fin.ext (by rw [Fin.val_cast, ncStepIdx_val]; change 0 = s.val - 1; omega)
        rw [hidx, ncStepWord_apply_idx, ite_eq_right hs0, Function.update_self, hbVal, ← hidx,
          ← hf_eq]
        exact congrArg (_ * ·) (congrArg a (Fin.ext (by
          change (if 0 < s.val then _ else (⟨0 + 2, by omega⟩ : Fin (m + 4))).val = 2
          rw [ite_eq_right hs0])))
      · have hj' : Fin.cast hlen.symm j ≠ ncStepIdx hξ_ne := fun h ↦ hj (Fin.ext (by
          have hv := congrArg Fin.val h; rw [Fin.val_cast, ncStepIdx_val] at hv
          change j.val = s.val - 1 at hv; change j.val = 0; omega))
        rw [ncStepWord_apply_of_ne incl M hξ_ne a hj', Function.update_of_ne hj, ← hf_eq,
          Function.comp_apply]

/-- $\mathbb{C}[\mathfrak{S}_k]$-bimodule multilinearity for an `n`-ary map `(Fin n → A) → SkAlg k`.
-/
@[expose] def IsBimoduleMultilinear (incl : SkAlg k →⋆ₐ[ℂ] A) {n : ℕ}
    (F : (Fin n → A) → SkAlg k) : Prop :=
  (∀ (a : Fin n → A) (p : Fin n) (x y : A),
    F (Function.update a p (x + y)) = F (Function.update a p x) + F (Function.update a p y)) ∧
  (∀ (a : Fin n → A) (p : Fin n) (z : ℂ) (x : A),
    F (Function.update a p (z • x)) = z • F (Function.update a p x)) ∧
  (∀ (a : Fin n → A) (p q : Fin n), p.val + 1 = q.val → ∀ b : SkAlg k,
    F (Function.update a p (a p * incl b)) = F (Function.update a q (incl b * a q))) ∧
  (∀ (hn : 0 < n) (a : Fin n → A) (b b' : SkAlg k),
    F (Function.update (Function.update a ⟨0, hn⟩ (incl b * a ⟨0, hn⟩))
        ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
        (Function.update a ⟨0, hn⟩ (incl b * a ⟨0, hn⟩)
          ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ * incl b')) = b * F a * b')

theorem isBimoduleMultilinear_mul_left {n : ℕ} {incl : SkAlg k →⋆ₐ[ℂ] A}
    {F : (Fin n → A) → SkAlg k} (hF : IsBimoduleMultilinear incl F) (hn : 0 < n)
    (a : Fin n → A) (b : SkAlg k) :
    F (Function.update a ⟨0, hn⟩ (incl b * a ⟨0, hn⟩)) = b * F a := by
  have h := hF.2.2.2 hn a b 1; rwa [map_one, mul_one, Function.update_eq_self, mul_one] at h

theorem isBimoduleMultilinear_mul_right {n : ℕ} {incl : SkAlg k →⋆ₐ[ℂ] A}
    {F : (Fin n → A) → SkAlg k} (hF : IsBimoduleMultilinear incl F) (hn : 0 < n)
    (a : Fin n → A) (b' : SkAlg k) :
    F (Function.update a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      (a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ * incl b')) = F a * b' := by
  have h := hF.2.2.2 hn a 1 b'
  rwa [show Function.update a ⟨0, hn⟩ (incl 1 * a ⟨0, hn⟩) = a by
    rw [map_one, one_mul, Function.update_eq_self], one_mul] at h

private lemma isBimoduleMultilinear_ncExtension_middle {n : ℕ} (incl : SkAlg k →⋆ₐ[ℂ] A)
    (M : ∀ m : ℕ, (Fin m → A) → SkAlg k) {ξ : NCFin (n + 1)} (hξ : ξ ≠ ⊤)
    (hMm : IsBimoduleMultilinear incl (M (ncFirstBlock (Nat.succ_pos n) ξ).card))
    (hred : IsBimoduleMultilinear incl (ncExtension incl M (ncFirstReduce (Nat.succ_pos n) ξ)))
    (a : Fin (n + 1) → A) (p q : Fin (n + 1)) (hpq : p.val + 1 = q.val) (b : SkAlg k) :
    ncExtension incl M ξ (Function.update a p (a p * incl b)) =
      ncExtension incl M ξ (Function.update a q (incl b * a q)) := by
  set i := ncFirstStart (Nat.succ_pos n) ξ; set m := (ncFirstBlock (Nat.succ_pos n) ξ).card
  set hm_le : i.val + m ≤ n + 1 := ncFirstBlock_add_le (Nat.succ_pos n) ξ
  set e := ncSkipEmb hm_le
  have hm_pos : 0 < m := Finset.card_pos.2 (ξ.1.nonempty_of_mem_parts (ncFirstBlock_mem _ ξ))
  have hmn : m < n + 1 := lt_of_le_of_ne
    ((ncFirstBlock (Nat.succ_pos n) ξ).card_le_univ.trans_eq (Fintype.card_fin _))
    ((ncFirstBlock_card_eq_iff _ ξ).not.2 hξ)
  have hidx_val : (ncStepIdx hξ).val = i.val - 1 := ncStepIdx_val hξ
  have he_lt {r : Fin (n + 1 - m)} (hr : r.val < i.val) : (e r).val = r.val := by
    rw [ncSkipEmb_val, ite_eq_left hr]
  have he_ge {r : Fin (n + 1 - m)} (hr : i.val ≤ r.val) : (e r).val = r.val + m := by
    rw [ncSkipEmb_val, ite_eq_right (Nat.not_lt.mpr hr)]
  rw [ncExtension_eq_stepWord incl M hξ, ncExtension_eq_stepWord incl M hξ]
  by_cases hp_lt : p.val + 1 < i.val
  · let rp : Fin (n + 1 - m) := ⟨p.val, by omega⟩; let rq : Fin (n + 1 - m) := ⟨q.val, by omega⟩
    have herp : e rp = p := Fin.ext (he_lt (by change p.val < i.val; omega))
    have herq : e rq = q := Fin.ext (he_lt (by change q.val < i.val; omega))
    have hpi : rp ≠ ncStepIdx hξ := fun h ↦ by
      have := congrArg Fin.val h; rw [hidx_val] at this; change p.val = i.val - 1 at this; omega
    have hi_pos : 0 < i.val := by omega
    rw [ncStepWord_update_out incl M hξ herp (Or.inl (by omega)),
      ncStepWord_update_out incl M hξ herq (Or.inl (by omega))]; dsimp only; rw [ite_eq_right hpi]
    have hbase_p : ncStepWord incl M hξ a rp = a p := by
      rw [ncStepWord_apply_of_ne incl M hξ a hpi, herp]
    have hmid := hred.2.2.1 (ncStepWord incl M hξ a) rp rq hpq b
    by_cases hqi : rq = ncStepIdx hξ
    · rw [ite_eq_left hqi, ite_eq_left hi_pos]
      rw [hbase_p, hqi, ncStepWord_apply_idx, ite_eq_left hi_pos, ← hqi, herq, ← mul_assoc] at hmid
      rw [hmid, hqi, ncStepWord_update_idx]
    · rw [ite_eq_right hqi]
      rw [ncStepWord_apply_of_ne incl M hξ a hqi, herq, hbase_p] at hmid; exact hmid
  · by_cases hp_eq : p.val + 1 = i.val
    · have hi_pos : 0 < i.val := by omega
      have heidx : e (ncStepIdx hξ) = p := Fin.ext (by
        rw [he_lt (by rw [hidx_val]; omega), hidx_val]; omega)
      rw [ncStepWord_update_out incl M hξ heidx (Or.inl (by omega)),
        ncStepWord_update_in incl M hξ ⟨by omega, by omega⟩]
      dsimp only; rw [ite_eq_left rfl, ite_eq_left hi_pos, ite_eq_left hi_pos,
        show (⟨q.val - i.val, by omega⟩ : Fin m) = ⟨0, hm_pos⟩ from
          Fin.ext (by change q.val - i.val = 0; omega),
        show a q = (a ∘ ncBlockEmb i.val m hm_le) ⟨0, hm_pos⟩ from
          congrArg a (Fin.ext (by rw [ncBlockEmb_val]; change q.val = i.val + 0; omega)),
        isBimoduleMultilinear_mul_left hMm hm_pos, map_mul, heidx, mul_assoc]
    · by_cases hq_in_lt : q.val < i.val + m
      · rw [ncStepWord_update_in incl M hξ ⟨by omega, by omega⟩,
          ncStepWord_update_in incl M hξ ⟨by omega, hq_in_lt⟩]; dsimp only
        have hmid := hMm.2.2.1 (a ∘ ncBlockEmb i.val m hm_le)
          ⟨p.val - i.val, by omega⟩ ⟨q.val - i.val, by omega⟩
          (by change p.val - i.val + 1 = q.val - i.val; omega) b
        rw [show (a ∘ ncBlockEmb i.val m hm_le) ⟨p.val - i.val, by omega⟩ = a p from
            congrArg a (Fin.ext (by
              rw [ncBlockEmb_val]; change i.val + (p.val - i.val) = _; omega)),
          show (a ∘ ncBlockEmb i.val m hm_le) ⟨q.val - i.val, by omega⟩ = a q from
            congrArg a (Fin.ext (by
              rw [ncBlockEmb_val]; change i.val + (q.val - i.val) = _; omega))]
          at hmid
        rw [hmid]
      · by_cases hq_eq : q.val = i.val + m
        · let rq : Fin (n + 1 - m) := ⟨i.val, by omega⟩
          have herq : e rq = q :=
            Fin.ext (by rw [he_ge (le_rfl : i.val ≤ rq.val)]; change i.val + m = q.val; omega)
          rw [ncStepWord_update_in incl M hξ ⟨by omega, by omega⟩,
            ncStepWord_update_out incl M hξ herq (Or.inr (by omega))]; dsimp only
          have hplast : (⟨p.val - i.val, by omega⟩ : Fin m) =
              ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩ :=
            Fin.ext (by change p.val - i.val = m - 1; omega)
          rw [hplast,
            show a p = (a ∘ ncBlockEmb i.val m hm_le) ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩ from
              congrArg a (Fin.ext (by
                rw [ncBlockEmb_val]; change p.val = i.val + (m - 1); omega)),
            isBimoduleMultilinear_mul_right hMm hm_pos, map_mul]
          by_cases hi_pos : 0 < i.val
          · have hqi : rq ≠ ncStepIdx hξ := fun h ↦ by
              have := congrArg Fin.val h; rw [hidx_val] at this
              change i.val = i.val - 1 at this; omega
            rw [ite_eq_left hi_pos, ite_eq_right hqi]
            have hmid := hred.2.2.1 (ncStepWord incl M hξ a) (ncStepIdx hξ) rq
              (by rw [hidx_val]; change i.val - 1 + 1 = i.val; omega) b
            rw [ncStepWord_apply_idx, ite_eq_left hi_pos,
              ncStepWord_apply_of_ne incl M hξ a hqi, herq] at hmid
            rw [← hmid, ncStepWord_update_idx, mul_assoc]
          · have hrq_idx : rq = ncStepIdx hξ :=
              Fin.ext (by rw [hidx_val]; change i.val = i.val - 1; omega)
            rw [ite_eq_right hi_pos, ite_eq_left hrq_idx, ite_eq_right hi_pos,
              ← hrq_idx, herq, mul_assoc]
        · let rp : Fin (n + 1 - m) := ⟨p.val - m, by omega⟩
          let rq : Fin (n + 1 - m) := ⟨q.val - m, by omega⟩
          have herp : e rp = p := Fin.ext (by
            rw [he_ge (by change i.val ≤ p.val - m; omega)]; change p.val - m + m = p.val; omega)
          have herq : e rq = q := Fin.ext (by
            rw [he_ge (by change i.val ≤ q.val - m; omega)]; change q.val - m + m = q.val; omega)
          have hqi : rq ≠ ncStepIdx hξ := fun h ↦ by
            have := congrArg Fin.val h; rw [hidx_val] at this
            change q.val - m = i.val - 1 at this; omega
          rw [ncStepWord_update_out incl M hξ herp (Or.inr (by omega)),
            ncStepWord_update_out incl M hξ herq (Or.inr (by omega))]; dsimp only
          rw [ite_eq_right hqi]
          have hbase_q : ncStepWord incl M hξ a rq = a q := by
            rw [ncStepWord_apply_of_ne incl M hξ a hqi, herq]
          have hmid := hred.2.2.1 (ncStepWord incl M hξ a) rp rq
            (by change p.val - m + 1 = q.val - m; omega) b
          by_cases hpi : rp = ncStepIdx hξ
          · have hi_neg : ¬ 0 < i.val := by
              have := congrArg Fin.val hpi; rw [hidx_val] at this
              change p.val - m = i.val - 1 at this; omega
            rw [ite_eq_left hpi, ite_eq_right hi_neg]
            rw [hpi, ncStepWord_apply_idx, ite_eq_right hi_neg, ← hpi, herp, hbase_q] at hmid
            rw [← hmid, hpi, ncStepWord_update_idx, mul_assoc]
          · rw [ite_eq_right hpi]
            rw [ncStepWord_apply_of_ne incl M hξ a hpi, herp, hbase_q] at hmid; exact hmid

private lemma isBimoduleMultilinear_ncExtension_outer {n : ℕ} (incl : SkAlg k →⋆ₐ[ℂ] A)
    (M : ∀ m : ℕ, (Fin m → A) → SkAlg k) {ξ : NCFin (n + 1)} (hξ : ξ ≠ ⊤)
    (hMm : IsBimoduleMultilinear incl (M (ncFirstBlock (Nat.succ_pos n) ξ).card))
    (hred : IsBimoduleMultilinear incl (ncExtension incl M (ncFirstReduce (Nat.succ_pos n) ξ)))
    (hn : 0 < n + 1) (a : Fin (n + 1) → A) (b b' : SkAlg k) :
    ncExtension incl M ξ
        (Function.update (Function.update a ⟨0, hn⟩ (incl b * a ⟨0, hn⟩))
          ⟨n + 1 - 1, Nat.sub_lt hn Nat.one_pos⟩
          (Function.update a ⟨0, hn⟩ (incl b * a ⟨0, hn⟩)
            ⟨n + 1 - 1, Nat.sub_lt hn Nat.one_pos⟩ * incl b')) =
      b * ncExtension incl M ξ a * b' := by
  set i := ncFirstStart (Nat.succ_pos n) ξ; set m := (ncFirstBlock (Nat.succ_pos n) ξ).card
  set hm_le : i.val + m ≤ n + 1 := ncFirstBlock_add_le (Nat.succ_pos n) ξ
  set e := ncSkipEmb hm_le
  have hm_pos : 0 < m := Finset.card_pos.2 (ξ.1.nonempty_of_mem_parts (ncFirstBlock_mem _ ξ))
  have hmn : m < n + 1 := lt_of_le_of_ne
    ((ncFirstBlock (Nat.succ_pos n) ξ).card_le_univ.trans_eq (Fintype.card_fin _))
    ((ncFirstBlock_card_eq_iff _ ξ).not.2 hξ)
  have hidx_val : (ncStepIdx hξ).val = i.val - 1 := ncStepIdx_val hξ
  have hred_pos : 0 < n + 1 - m := by omega
  let f0 : Fin (n + 1) := ⟨0, hn⟩
  let fl : Fin (n + 1) := ⟨n + 1 - 1, Nat.sub_lt hn Nat.one_pos⟩
  let r0 : Fin (n + 1 - m) := ⟨0, hred_pos⟩
  let rl : Fin (n + 1 - m) := ⟨n + 1 - m - 1, Nat.sub_lt hred_pos Nat.one_pos⟩
  have hleft_step (w : Fin (n + 1) → A) :
      ncStepWord incl M hξ (Function.update w f0 (incl b * w f0)) =
        Function.update (ncStepWord incl M hξ w) r0 (incl b * ncStepWord incl M hξ w r0) := by
    by_cases hi_pos : 0 < i.val
    · have her0 : e r0 = f0 := Fin.ext (by rw [ncSkipEmb_val, ite_eq_left hi_pos])
      rw [ncStepWord_update_out incl M hξ her0 (Or.inl hi_pos)]; dsimp only
      by_cases hr0i : r0 = ncStepIdx hξ
      · rw [ite_eq_left hr0i, ite_eq_left hi_pos, hr0i, ncStepWord_update_idx,
          ncStepWord_apply_idx, ite_eq_left hi_pos, ← hr0i, her0, mul_assoc]
      · rw [ite_eq_right hr0i, ncStepWord_apply_of_ne incl M hξ w hr0i, her0]
    · rw [ncStepWord_update_in incl M hξ (by change i.val ≤ 0 ∧ 0 < i.val + m; omega)]; dsimp only
      have hidx0 : ncStepIdx hξ = r0 := Fin.ext (by rw [hidx_val]; change i.val - 1 = 0; omega)
      rw [ite_eq_right hi_pos,
        show (⟨f0.val - i.val, by omega⟩ : Fin m) = ⟨0, hm_pos⟩ from
          Fin.ext (by change 0 - i.val = 0; omega),
        show w f0 = (w ∘ ncBlockEmb i.val m hm_le) ⟨0, hm_pos⟩ from
          congrArg w (Fin.ext (by rw [ncBlockEmb_val]; change 0 = i.val + 0; omega)),
        isBimoduleMultilinear_mul_left hMm hm_pos,
        map_mul, ← hidx0, ncStepWord_update_idx, ncStepWord_apply_idx, ite_eq_right hi_pos,
        mul_assoc]
  have hright_step (w : Fin (n + 1) → A) :
      ncStepWord incl M hξ (Function.update w fl (w fl * incl b')) =
        Function.update (ncStepWord incl M hξ w) rl (ncStepWord incl M hξ w rl * incl b') := by
    by_cases hlast_in : i.val + m = n + 1
    · have hi_pos : 0 < i.val := by omega
      have hidx_rl : ncStepIdx hξ = rl :=
        Fin.ext (by rw [hidx_val]; change i.val - 1 = n + 1 - m - 1; omega)
      rw [ncStepWord_update_in incl M hξ (by change i.val ≤ n + 1 - 1 ∧ _; omega)]; dsimp only
      have hfll : (⟨fl.val - i.val, by omega⟩ : Fin m) =
          ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩ :=
        Fin.ext (by change n + 1 - 1 - i.val = m - 1; omega)
      rw [ite_eq_left hi_pos, hfll,
        show w fl = (w ∘ ncBlockEmb i.val m hm_le) ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩ from
          congrArg w (Fin.ext (by rw [ncBlockEmb_val]; change n + 1 - 1 = i.val + (m - 1); omega)),
        isBimoduleMultilinear_mul_right hMm hm_pos,
        map_mul, ← hidx_rl, ncStepWord_update_idx, ncStepWord_apply_idx, ite_eq_left hi_pos,
        mul_assoc]
    · have herl : e rl = fl := Fin.ext (by
        rw [ncSkipEmb_val, ite_eq_right (by change ¬ n + 1 - m - 1 < i.val; omega)]
        change n + 1 - m - 1 + m = n + 1 - 1; omega)
      rw [ncStepWord_update_out incl M hξ herl (Or.inr (by change i.val + m ≤ n + 1 - 1; omega))]
      dsimp only
      by_cases hrli : rl = ncStepIdx hξ
      · have hi_neg : ¬ 0 < i.val := by
          have := congrArg Fin.val hrli; rw [hidx_val] at this
          change n + 1 - m - 1 = i.val - 1 at this; omega
        rw [ite_eq_left hrli, ite_eq_right hi_neg, hrli, ncStepWord_update_idx,
          ncStepWord_apply_idx, ite_eq_right hi_neg, ← hrli, herl, mul_assoc]
      · rw [ite_eq_right hrli, ncStepWord_apply_of_ne incl M hξ w hrli, herl]
  rw [ncExtension_eq_stepWord incl M hξ, ncExtension_eq_stepWord incl M hξ,
    hright_step, hleft_step]
  exact hred.2.2.2 hred_pos (ncStepWord incl M hξ a) b b'

/-- Inductive step showing `ncExtension incl M ξ` is bimodule multilinear. -/
theorem isBimoduleMultilinear_ncExtension_step {n : ℕ} (incl : SkAlg k →⋆ₐ[ℂ] A)
    (M : ∀ m : ℕ, (Fin m → A) → SkAlg k) {ξ : NCFin (n + 1)} (hξ : ξ ≠ ⊤)
    (hM : ∀ m, 0 < m → m < n + 1 → IsBimoduleMultilinear incl (M m))
    (hred : IsBimoduleMultilinear incl (ncExtension incl M (ncFirstReduce (Nat.succ_pos n) ξ))) :
    IsBimoduleMultilinear incl (ncExtension incl M ξ) := by
  set i := ncFirstStart (Nat.succ_pos n) ξ; set B := ncFirstBlock (Nat.succ_pos n) ξ
  have hm_pos : 0 < B.card := Finset.card_pos.2 (ξ.1.nonempty_of_mem_parts (ncFirstBlock_mem _ ξ))
  have hmn : B.card < n + 1 := lt_of_le_of_ne
    (B.card_le_univ.trans_eq (Fintype.card_fin _)) ((ncFirstBlock_card_eq_iff _ ξ).not.2 hξ)
  have hMm := hM B.card hm_pos hmn
  have hp_out {p : Fin (n + 1)} (hpB : p ∉ B) : p.val < i.val ∨ i.val + B.card ≤ p.val := by
    have hiff := (ncFirstBlock_bounds (Nat.succ_pos n) ξ).2 p
    by_cases h1 : p.val < i.val
    · exact Or.inl h1
    · refine Or.inr ?_; by_contra h2
      exact hpB (hiff.2 ⟨Nat.le_of_not_lt h1, Nat.lt_of_not_ge h2⟩)
  refine ⟨fun a p x y ↦ ?_, fun a p z x ↦ ?_,
    isBimoduleMultilinear_ncExtension_middle incl M hξ hMm hred,
    isBimoduleMultilinear_ncExtension_outer incl M hξ hMm hred⟩
  · rw [ncExtension_eq_stepWord incl M hξ, ncExtension_eq_stepWord incl M hξ,
      ncExtension_eq_stepWord incl M hξ]
    by_cases hpB : p ∈ B
    · have hb := ((ncFirstBlock_bounds (Nat.succ_pos n) ξ).2 p).1 hpB
      rw [ncStepWord_update_in incl M hξ hb, ncStepWord_update_in incl M hξ hb,
        ncStepWord_update_in incl M hξ hb]; dsimp only; rw [hMm.1, map_add]
      by_cases hi : 0 < i.val
      · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi, mul_add, hred.1]
      · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi, add_mul, hred.1]
    · obtain ⟨q, hqp⟩ := (mem_range_ncSkipEmb_iff (ncFirstBlock_add_le (Nat.succ_pos n) ξ) p).2
        (hp_out hpB)
      rw [ncStepWord_update_out incl M hξ hqp (hp_out hpB),
        ncStepWord_update_out incl M hξ hqp (hp_out hpB),
        ncStepWord_update_out incl M hξ hqp (hp_out hpB)]; dsimp only
      by_cases hqi : q = ncStepIdx hξ
      · rw [ite_eq_left hqi, ite_eq_left hqi, ite_eq_left hqi]
        by_cases hi : 0 < i.val
        · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi, add_mul, hred.1]
        · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi, mul_add, hred.1]
      · rw [ite_eq_right hqi, ite_eq_right hqi, ite_eq_right hqi, hred.1]
  · rw [ncExtension_eq_stepWord incl M hξ, ncExtension_eq_stepWord incl M hξ]
    by_cases hpB : p ∈ B
    · have hb := ((ncFirstBlock_bounds (Nat.succ_pos n) ξ).2 p).1 hpB
      rw [ncStepWord_update_in incl M hξ hb, ncStepWord_update_in incl M hξ hb]
      dsimp only; rw [hMm.2.1, map_smul]
      by_cases hi : 0 < i.val
      · rw [ite_eq_left hi, ite_eq_left hi, mul_smul_comm, hred.2.1]
      · rw [ite_eq_right hi, ite_eq_right hi, smul_mul_assoc, hred.2.1]
    · obtain ⟨q, hqp⟩ := (mem_range_ncSkipEmb_iff (ncFirstBlock_add_le (Nat.succ_pos n) ξ) p).2
        (hp_out hpB)
      rw [ncStepWord_update_out incl M hξ hqp (hp_out hpB),
        ncStepWord_update_out incl M hξ hqp (hp_out hpB)]; dsimp only
      by_cases hqi : q = ncStepIdx hξ
      · rw [ite_eq_left hqi, ite_eq_left hqi]
        by_cases hi : 0 < i.val
        · rw [ite_eq_left hi, ite_eq_left hi, smul_mul_assoc, hred.2.1]
        · rw [ite_eq_right hi, ite_eq_right hi, mul_smul_comm, hred.2.1]
      · rw [ite_eq_right hqi, ite_eq_right hqi, hred.2.1]

end NcExtensionProps

end Papers.arxiv_2307_11439
