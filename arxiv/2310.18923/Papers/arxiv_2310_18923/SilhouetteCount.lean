module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédérique Bassino, Cyril Nicaud, Pascal
   Weil, "Random Generation of Subgroups of the Modular Group with a Fixed Isomorphism Type",
   arXiv:2310.18923, https://arxiv.org/abs/2310.18923v2, DOI: https://doi.org/10.37236/12559.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18923.LabeledGraph
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Renyi.Entropy
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting and Random Generation of Silhouette Graphs

Formalization of Proposition 4.7 and Algorithm 1 (`rsilh`) from Bassino, Nicaud, and Weil,
*Random Generation of Subgroups of the Modular Group with a Fixed Isomorphism Type*
(`arXiv:2310.18923`).
-/

namespace Papers.arxiv_2310_18923

public section

open scoped ENNReal NNReal

/-! ### Part 1: Fixed-Point-Free Involutions $t_2(2n)$ and 3-Cycle Permutations $t_3(3n)$ -/

/-- Number $t_2(2n) = \prod_{i=1}^n (2i - 1)$ of fixed-point-free involutions on $2n$ elements. -/
def t2 (n : ℕ) : ℕ := ∏ i ∈ Finset.Icc 1 n, (2 * i - 1)
theorem t2_def (n : ℕ) : t2 n = ∏ i ∈ Finset.Icc 1 n, (2 * i - 1) := by rfl

/-- Number $t_3(3n) = \prod_{i=1}^n (3i - 1)(3i - 2)$ of 3-cycle permutations on $3n$ elements. -/
def t3 (n : ℕ) : ℕ := ∏ i ∈ Finset.Icc 1 n, (3 * i - 1) * (3 * i - 2)
theorem t3_def (n : ℕ) : t3 n = ∏ i ∈ Finset.Icc 1 n, (3 * i - 1) * (3 * i - 2) := by rfl

private lemma Icc_one_succ (n : ℕ) : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

@[simp] theorem t2_zero : t2 0 = 1 := by simp [t2_def]
theorem t2_succ (n : ℕ) : t2 (n + 1) = (2 * n + 1) * t2 n := by
  rw [t2_def, t2_def, Icc_one_succ, Finset.prod_insert (by simp)]; congr 1

@[simp] theorem t3_zero : t3 0 = 1 := by simp [t3_def]
theorem t3_succ (n : ℕ) : t3 (n + 1) = (3 * n + 2) * (3 * n + 1) * t3 n := by
  rw [t3_def, t3_def, Icc_one_succ, Finset.prod_insert (by simp)]; congr 1

/-- Exact factorial identity $2^n n!\, t_2(2n) = (2n)!$. -/
theorem t2_mul_denom (n : ℕ) : 2 ^ n * n.factorial * t2 n = (2 * n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [t2_succ, Nat.factorial_succ, pow_succ, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, ← ih]; ring

/-- Quotient form $t_2(2n) = (2n)! / (2^n n!)$. -/
theorem t2_eq_div (n : ℕ) : t2 n = (2 * n).factorial / (2 ^ n * n.factorial) :=
  Nat.eq_div_of_mul_eq_right (by positivity) (t2_mul_denom n)

/-- Exact factorial identity $3^n n!\, t_3(3n) = (3n)!$. -/
theorem t3_mul_denom (n : ℕ) : 3 ^ n * n.factorial * t3 n = (3 * n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [t3_succ, Nat.factorial_succ, pow_succ, show 3 * (n + 1) = (3 * n + 2) + 1 by omega,
      Nat.factorial_succ, show 3 * n + 2 = (3 * n + 1) + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ, ← ih]; ring

/-- Quotient form $t_3(3n) = (3n)! / (3^n n!)$. -/
theorem t3_eq_div (n : ℕ) : t3 n = (3 * n).factorial / (3 ^ n * n.factorial) :=
  Nat.eq_div_of_mul_eq_right (by positivity) (t3_mul_denom n)

/-- Fixed-point-free involutions on `α`: permutations with no fixed points and $\sigma^2 = 1$. -/
abbrev FPFInvolution (α : Type*) : Type _ :=
  { σ : Equiv.Perm α // ∀ x, σ x ≠ x ∧ σ (σ x) = x }

/-- Permutations of `α` decomposing into disjoint 3-cycles: no fixed points and $\sigma^3 = 1$. -/
abbrev ThreeCyclePerm (α : Type*) : Type _ :=
  { σ : Equiv.Perm α // ∀ x, σ x ≠ x ∧ σ (σ (σ x)) = x }

theorem ThreeCyclePerm.sq_ne {α : Type*} (σ : ThreeCyclePerm α) (x : α) : σ.1 (σ.1 x) ≠ x := by
  intro h; have h1 := (σ.2 x).2; rw [h] at h1; exact (σ.2 x).1 h1

/-- Transport of fixed-point-free involutions along an equivalence `e : α ≃ β`. -/
def fpfInvolutionCongr {α β : Type*} (e : α ≃ β) : FPFInvolution α ≃ FPFInvolution β where
  toFun σ := ⟨Equiv.permCongr e σ.1, fun y ↦
    ⟨fun h ↦ (σ.2 (e.symm y)).1 (by simpa [Equiv.permCongr_apply] using congr_arg e.symm h),
     by simp [Equiv.permCongr_apply, (σ.2 (e.symm y)).2]⟩⟩
  invFun τ := ⟨Equiv.permCongr e.symm τ.1, fun x ↦
    ⟨fun h ↦ (τ.2 (e x)).1 (by simpa [Equiv.permCongr_apply] using congr_arg e h),
     by simp [Equiv.permCongr_apply, (τ.2 (e x)).2]⟩⟩
  left_inv _ := by ext x; simp [Equiv.permCongr_apply]
  right_inv _ := by ext y; simp [Equiv.permCongr_apply]

/-- Transport of 3-cycle permutations along an equivalence `e : α ≃ β`. -/
def threeCyclePermCongr {α β : Type*} (e : α ≃ β) : ThreeCyclePerm α ≃ ThreeCyclePerm β where
  toFun σ := ⟨Equiv.permCongr e σ.1, fun y ↦
    ⟨fun h ↦ (σ.2 (e.symm y)).1 (by simpa [Equiv.permCongr_apply] using congr_arg e.symm h),
     by simp [Equiv.permCongr_apply, (σ.2 (e.symm y)).2]⟩⟩
  invFun τ := ⟨Equiv.permCongr e.symm τ.1, fun x ↦
    ⟨fun h ↦ (τ.2 (e x)).1 (by simpa [Equiv.permCongr_apply] using congr_arg e h),
     by simp [Equiv.permCongr_apply, (τ.2 (e x)).2]⟩⟩
  left_inv _ := by ext x; simp [Equiv.permCongr_apply]
  right_inv _ := by ext y; simp [Equiv.permCongr_apply]

private def fpfRestrictPred {α : Type*} (σ : FPFInvolution α) {P : α → Prop}
    (hP : ∀ x, P x → P (σ.1 x)) : FPFInvolution { z : α // P z } :=
  ⟨⟨fun z ↦ ⟨σ.1 z.1, hP z.1 z.2⟩, fun z ↦ ⟨σ.1 z.1, hP z.1 z.2⟩,
    fun z ↦ Subtype.ext (σ.2 z.1).2, fun z ↦ Subtype.ext (σ.2 z.1).2⟩,
   fun z ↦ ⟨fun h ↦ (σ.2 z.1).1 (congr_arg Subtype.val h), Subtype.ext (σ.2 z.1).2⟩⟩
private def threeCycleRestrictPred {α : Type*} (σ : ThreeCyclePerm α) {P : α → Prop}
    (hP : ∀ x, P x → P (σ.1 x)) : ThreeCyclePerm { z : α // P z } :=
  ⟨⟨fun z ↦ ⟨σ.1 z.1, hP z.1 z.2⟩, fun z ↦ ⟨σ.1 (σ.1 z.1), hP _ (hP z.1 z.2)⟩,
    fun z ↦ Subtype.ext (σ.2 z.1).2, fun z ↦ Subtype.ext (σ.2 z.1).2⟩,
   fun z ↦ ⟨fun h ↦ (σ.2 z.1).1 (congr_arg Subtype.val h), Subtype.ext (σ.2 z.1).2⟩⟩
private lemma cycleType_eq_replicate_of_prime {α : Type*} [Fintype α] [DecidableEq α]
    {p : ℕ} (hp : p.Prime) {σ : Equiv.Perm α} (hfpf : ∀ x, σ x ≠ x) (hpow : σ ^ p = 1) :
    σ.cycleType = Multiset.replicate (Fintype.card α / p) p ∧ p ∣ Fintype.card α := by
  have hall : ∀ c ∈ σ.cycleType, c = p := fun c hc ↦
    (hp.eq_one_or_self_of_dvd c ((Multiset.dvd_lcm hc).trans <|
      Equiv.Perm.lcm_cycleType σ ▸ orderOf_dvd_of_pow_eq_one hpow)).resolve_left
      (by have := Equiv.Perm.two_le_of_mem_cycleType hc; omega)
  have hrep : σ.cycleType = Multiset.replicate (Multiset.card σ.cycleType) p :=
    Multiset.eq_replicate.mpr ⟨rfl, hall⟩
  have hsup : σ.support = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun x ↦ Equiv.Perm.mem_support.mpr (hfpf x)
  have hsum : Multiset.card σ.cycleType * p = Fintype.card α := by
    have := Equiv.Perm.sum_cycleType σ
    rw [hrep, Multiset.sum_replicate, smul_eq_mul, hsup, Finset.card_univ] at this; exact this
  exact ⟨by rw [hrep, ← hsum, Nat.mul_div_cancel _ hp.pos],
    ⟨Multiset.card σ.cycleType, by rw [← hsum, mul_comm]⟩⟩

private lemma prime_perm_iff_cycleType {α : Type*} [Fintype α] [DecidableEq α]
    {p n : ℕ} (hp : p.Prime) (hcard : Fintype.card α = p * n) (σ : Equiv.Perm α) :
    ((∀ x, σ x ≠ x) ∧ σ ^ p = 1) ↔ σ.cycleType = Multiset.replicate n p := by
  constructor
  · rintro ⟨hfpf, hpow⟩
    have h1 := (cycleType_eq_replicate_of_prime hp hfpf hpow).1
    rwa [hcard, Nat.mul_div_cancel_left n hp.pos] at h1
  · intro hct
    have hsup : σ.support = Finset.univ := Finset.eq_univ_of_card _ <| by
      rw [← Equiv.Perm.sum_cycleType, hct, Multiset.sum_replicate, smul_eq_mul, hcard, mul_comm]
    refine ⟨fun x ↦ Equiv.Perm.mem_support.mp (hsup ▸ Finset.mem_univ x),
      orderOf_dvd_iff_pow_eq_one.mp ?_⟩
    rw [← Equiv.Perm.lcm_cycleType, hct]
    exact Multiset.lcm_dvd.mpr fun c hc ↦ by rw [Multiset.eq_of_mem_replicate hc]

private lemma card_prime_perm_mul {α : Type*} [Fintype α] [DecidableEq α]
    {p n : ℕ} (hp : p.Prime) (hcard : Fintype.card α = p * n) :
    Fintype.card { σ : Equiv.Perm α // (∀ x, σ x ≠ x) ∧ σ ^ p = 1 } *
      (p ^ n * n.factorial) = (p * n).factorial := by
  have heq : Fintype.card { σ : Equiv.Perm α // (∀ x, σ x ≠ x) ∧ σ ^ p = 1 } =
      (Finset.univ.filter fun g : Equiv.Perm α ↦ g.cycleType = Multiset.replicate n p).card := by
    rw [Fintype.card_subtype]; congr 1; ext g; simp [prime_perm_iff_cycleType hp hcard]
  rw [heq]; have hm := Equiv.Perm.card_of_cycleType_mul_eq (α := α) (Multiset.replicate n p)
  have hcnt : ∏ k ∈ (Multiset.replicate n p).toFinset,
      ((Multiset.replicate n p).count k).factorial = n.factorial := by
    cases n with
    | zero => simp
    | succ n =>
      simp only [Multiset.toFinset_replicate, Nat.succ_ne_zero, ↓reduceIte,
        Finset.prod_singleton, Multiset.count_replicate_self]
  have hsum : (Multiset.replicate n p).sum = p * n := by simp [mul_comm]
  have hprod : (Multiset.replicate n p).prod = p ^ n := by simp
  rw [hsum, hcard, Nat.sub_self, Nat.factorial_zero, one_mul, hprod, hcnt,
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨le_rfl, fun a ha ↦ by
      rw [Multiset.eq_of_mem_replicate ha]; exact hp.two_le⟩ h)] at hm
  exact hm

/-- Number of fixed-point-free involutions on any finite type of cardinality `2 * n` is `t2 n`. -/
theorem card_fpfInvolution_of_card {α : Type*} [Fintype α] [Fintype (FPFInvolution α)] {n : ℕ}
    (h : Fintype.card α = 2 * n) : Fintype.card (FPFInvolution α) = t2 n := by
  classical
  have h1 : Fintype.card (FPFInvolution α) =
      Fintype.card { σ : Equiv.Perm α // (∀ x, σ x ≠ x) ∧ σ ^ 2 = 1 } :=
    Fintype.card_congr <| Equiv.subtypeEquivRight fun σ ↦
      ⟨fun h ↦ ⟨fun x ↦ (h x).1, by ext x; simp [sq, (h x).2]⟩,
       fun ⟨h1, h2⟩ x ↦ ⟨h1 x, by simpa [sq] using Equiv.Perm.ext_iff.mp h2 x⟩⟩
  have h2 := card_prime_perm_mul Nat.prime_two h
  rw [← h1, ← t2_mul_denom n, mul_comm (2 ^ n * n.factorial)] at h2
  exact Nat.eq_of_mul_eq_mul_right (by positivity) h2

/-- Number of fixed-point-free involutions on `Fin (2 * n)` is $t_2(2n)$. -/
theorem card_fpfInvolution (n : ℕ) : Fintype.card (FPFInvolution (Fin (2 * n))) = t2 n :=
  card_fpfInvolution_of_card (Fintype.card_fin (2 * n))

/-- Number of 3-cycle permutations on any finite type of cardinality `3 * n` is `t3 n`. -/
theorem card_threeCyclePerm_of_card {α : Type*} [Fintype α] [Fintype (ThreeCyclePerm α)] {n : ℕ}
    (h : Fintype.card α = 3 * n) : Fintype.card (ThreeCyclePerm α) = t3 n := by
  classical
  have h1 : Fintype.card (ThreeCyclePerm α) =
      Fintype.card { σ : Equiv.Perm α // (∀ x, σ x ≠ x) ∧ σ ^ 3 = 1 } :=
    Fintype.card_congr <| Equiv.subtypeEquivRight fun σ ↦
      ⟨fun h ↦ ⟨fun x ↦ (h x).1, by ext x; simp [pow_succ, (h x).2]⟩,
       fun ⟨h1, h2⟩ x ↦ ⟨h1 x, by simpa [pow_succ] using Equiv.Perm.ext_iff.mp h2 x⟩⟩
  have h2 := card_prime_perm_mul Nat.prime_three h
  rw [← h1, ← t3_mul_denom n, mul_comm (3 ^ n * n.factorial)] at h2
  exact Nat.eq_of_mul_eq_mul_right (by positivity) h2

/-- Number of 3-cycle permutations on `Fin (3 * n)` is $t_3(3n)$. -/
theorem card_threeCyclePerm (n : ℕ) : Fintype.card (ThreeCyclePerm (Fin (3 * n))) = t3 n :=
  card_threeCyclePerm_of_card (Fintype.card_fin (3 * n))

/-! ### Part 2: Connected Pairs, Silhouette Bijection, and Proposition 4.7 -/

/-- Undirected adjacency relation induced by a pair `(s₂, s₃)` of permutations. -/
def PermPairAdj {α : Type*} (s₂ s₃ : Equiv.Perm α) (u v : α) : Prop :=
  s₂ u = v ∨ s₃ u = v ∨ s₃ v = u

theorem permPairAdj_iff {α : Type*} (s₂ s₃ : Equiv.Perm α) (u v : α) :
    PermPairAdj s₂ s₃ u v ↔ s₂ u = v ∨ s₃ u = v ∨ s₃ v = u := Iff.rfl

/-- Connectivity of the silhouette graph determined by two permutations `(s₂, s₃)`. -/
def IsConnectedPair {α : Type*} (s₂ s₃ : Equiv.Perm α) : Prop :=
  Nonempty α ∧ ∀ u v : α, Relation.ReflTransGen (PermPairAdj s₂ s₃) u v

theorem isConnectedPair_iff {α : Type*} (s₂ s₃ : Equiv.Perm α) :
    IsConnectedPair s₂ s₃ ↔
      Nonempty α ∧ ∀ u v : α, Relation.ReflTransGen (PermPairAdj s₂ s₃) u v := Iff.rfl

private lemma rtg_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} (f : α → β)
    (hf : ∀ a b, r a b → s (f a) (f b)) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen s (f a) (f b) := by
  induction h with | refl => exact .refl | tail _ hbc ih => exact ih.tail (hf _ _ hbc)

private lemma reflTransGen_symm_permPairAdj {α : Type*} {s₂ : FPFInvolution α}
    {s₃ : Equiv.Perm α} {u v : α} (h : Relation.ReflTransGen (PermPairAdj s₂.1 s₃) u v) :
    Relation.ReflTransGen (PermPairAdj s₂.1 s₃) v u := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih =>
    refine (Relation.ReflTransGen.single ?_).trans ih
    exact hbc.elim (fun h ↦ Or.inl (by rw [← h, (s₂.2 _).2]))
      (fun h ↦ h.elim (fun h ↦ Or.inr (Or.inr h)) (fun h ↦ Or.inr (Or.inl h)))

/-- Any finite type admitting a fixed-point-free involution has even cardinality. -/
theorem two_dvd_card_of_fpfInvolution {α : Type*} [Fintype α] (σ : FPFInvolution α) :
    2 ∣ Fintype.card α := by
  classical
  exact (cycleType_eq_replicate_of_prime Nat.prime_two (fun x ↦ (σ.2 x).1)
    (by ext x; simp [sq, (σ.2 x).2])).2

/-- Any finite type admitting a 3-cycle permutation has cardinality divisible by 3. -/
theorem three_dvd_card_of_threeCyclePerm {α : Type*} [Fintype α] (σ : ThreeCyclePerm α) :
    3 ∣ Fintype.card α := by
  classical
  exact (cycleType_eq_replicate_of_prime Nat.prime_three (fun x ↦ (σ.2 x).1)
    (by ext x; simp [pow_succ, (σ.2 x).2])).2

private lemma isConnectedPair_congr_mpr {α β : Type*} (e : α ≃ β) {s₂ s₃ : Equiv.Perm α}
    (h : IsConnectedPair s₂ s₃) :
    IsConnectedPair (Equiv.permCongr e s₂) (Equiv.permCongr e s₃) :=
  ⟨⟨e h.1.some⟩, fun x y ↦ by
    simpa using rtg_map e
      (fun _ _ hbc ↦ by
        rw [permPairAdj_iff] at hbc ⊢
        simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]
        exact hbc)
      (h.2 (e.symm x) (e.symm y))⟩

private def connectedPairCongr {α β : Type*} (e : α ≃ β) :
    { p : FPFInvolution α × ThreeCyclePerm α // IsConnectedPair p.1.1 p.2.1 } ≃
      { p : FPFInvolution β × ThreeCyclePerm β // IsConnectedPair p.1.1 p.2.1 } where
  toFun p := ⟨(fpfInvolutionCongr e p.1.1, threeCyclePermCongr e p.1.2),
    isConnectedPair_congr_mpr e p.2⟩
  invFun q := ⟨((fpfInvolutionCongr e).symm q.1.1, (threeCyclePermCongr e).symm q.1.2),
    isConnectedPair_congr_mpr e.symm q.2⟩
  left_inv _ := by apply Subtype.ext; ext <;> simp [fpfInvolutionCongr, threeCyclePermCongr]
  right_inv _ := by apply Subtype.ext; ext <;> simp [fpfInvolutionCongr, threeCyclePermCongr]

private def edgeOf {m : ℕ} (σ : Equiv.Perm (Fin m)) (u : ℕ) : Option ℕ :=
  if h : 1 ≤ u ∧ u ≤ m then some ((σ ⟨u - 1, by omega⟩).1 + 1) else none

private lemma edgeOf_apply {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    edgeOf σ (i.1 + 1) = some ((σ i).1 + 1) := by
  have hi : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ m := ⟨by omega, by have := i.2; omega⟩
  simp only [edgeOf, hi]; exact congr_arg (fun j ↦ some ((σ j).1 + 1)) (Fin.ext (by simp))

private lemma edgeOf_mem {m : ℕ} (σ : Equiv.Perm (Fin m)) {u v : ℕ} (h : edgeOf σ u = some v) :
    u ∈ Finset.Icc 1 m ∧ v ∈ Finset.Icc 1 m := by
  rw [edgeOf] at h; split_ifs at h with hu
  obtain rfl := Option.some.inj h; have := (σ ⟨u - 1, by omega⟩).2
  exact ⟨Finset.mem_Icc.mpr hu, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

private lemma edgeOf_no_fixed {m : ℕ} {σ : Equiv.Perm (Fin m)} (hfpf : ∀ i, σ i ≠ i) :
    ((Finset.Icc 1 m).filter fun v ↦ edgeOf σ v = some v).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v hv heq; have hv' := Finset.mem_Icc.mp hv
  have h1 := edgeOf_apply σ ⟨v - 1, by omega⟩; rw [show v - 1 + 1 = v by omega] at h1
  rw [h1, Option.some.injEq] at heq; exact hfpf ⟨v - 1, by omega⟩ (Fin.ext (by dsimp; omega))

private lemma silhouette_verts {n : ℕ} (Γ : LabeledCRGraph ⟨6 * n, 3 * n, 0, 0, 0⟩) :
    Γ.1.verts = Finset.Icc 1 (6 * n) := by
  have h1 := Γ.2.1
  have h2 : Γ.1.verts.card = 6 * n := by
    simpa [WeakLabeledGraph.combType_n] using congr_arg CombType.n Γ.2.2
  rwa [WeakLabeledGraph.isProperlyLabeled_iff, h2] at h1

private lemma silhouette_aEdge_exists {n : ℕ} (Γ : LabeledCRGraph ⟨6 * n, 3 * n, 0, 0, 0⟩)
    (i : Fin (6 * n)) : ∃ w : Fin (6 * n), Γ.1.aEdge (i.1 + 1) = some (w.1 + 1) := by
  have hv := silhouette_verts Γ
  have ha := Γ.1.hasA (i.1 + 1) (by rw [hv, Finset.mem_Icc]; have := i.2; omega)
  cases h : Γ.1.aEdge (i.1 + 1) with
  | none => rw [h] at ha; simp at ha
  | some w =>
    have hw := Finset.mem_Icc.mp (hv ▸ (Γ.1.aEdge_mem h).2)
    exact ⟨⟨w - 1, by omega⟩, by simp [show w - 1 + 1 = w by omega]⟩

private lemma silhouette_bEdge_exists {n : ℕ} (Γ : LabeledCRGraph ⟨6 * n, 3 * n, 0, 0, 0⟩)
    (i : Fin (6 * n)) : ∃ w : Fin (6 * n), Γ.1.bEdge (i.1 + 1) = some (w.1 + 1) := by
  classical
  have hv := silhouette_verts Γ
  have hsome : (Γ.1.bEdge (i.1 + 1)).isSome := by
    rcases Γ.1.hasB (i.1 + 1) (by rw [hv, Finset.mem_Icc]; have := i.2; omega) with h | ⟨u, hu, hbu⟩
    · exact h
    · have hl3 : Γ.1.combType.l₃ = 0 := congr_arg CombType.l₃ Γ.2.2
      rw [WeakLabeledGraph.combType_l₃] at hl3
      have hne : i.1 + 1 ≠ u := fun heq ↦ by
        have hp : 0 < (Γ.1.verts.filter fun v ↦ Γ.1.bEdge v = some v).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, heq ▸ hbu⟩⟩; omega
      have hk3 : Γ.1.combType.k₃ = 0 := congr_arg CombType.k₃ Γ.2.2
      rw [WeakLabeledGraph.combType_k₃] at hk3
      cases hbv : Γ.1.bEdge (i.1 + 1) with
      | none =>
        have hp : 0 < (Γ.1.verts.filter fun v ↦
            ∃ w, w ≠ v ∧ Γ.1.bEdge v = some w ∧ Γ.1.bEdge w = none).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, i.1 + 1, hne, hbu, hbv⟩⟩; omega
      | some _ => rfl
  cases h : Γ.1.bEdge (i.1 + 1) with
  | none => rw [h] at hsome; simp at hsome
  | some w =>
    have hw := Finset.mem_Icc.mp (hv ▸ (Γ.1.bEdge_mem h).2)
    exact ⟨⟨w - 1, by omega⟩, by simp [show w - 1 + 1 = w by omega]⟩

private noncomputable def silhouetteToPair {n : ℕ} (hn : 1 ≤ n)
    (Γ : LabeledCRGraph ⟨6 * n, 3 * n, 0, 0, 0⟩) :
    { p : FPFInvolution (Fin (6 * n)) × ThreeCyclePerm (Fin (6 * n)) //
        IsConnectedPair p.1.1 p.2.1 } := by
  classical
  have hv := silhouette_verts Γ
  have hmem : ∀ i : Fin (6 * n), i.1 + 1 ∈ Γ.1.verts := fun i ↦ by
    rw [hv, Finset.mem_Icc]; have := i.2; omega
  let f₂ := fun i ↦ (silhouette_aEdge_exists Γ i).choose
  have hf₂ : ∀ i, Γ.1.aEdge (i.1 + 1) = some ((f₂ i).1 + 1) :=
    fun i ↦ (silhouette_aEdge_exists Γ i).choose_spec
  have hf₂_inv : ∀ i, f₂ (f₂ i) = i := fun i ↦
    Fin.ext (by have := Option.some.inj ((Γ.1.aEdge_symm (hf₂ i)).symm.trans (hf₂ (f₂ i))); omega)
  let s₂ : FPFInvolution (Fin (6 * n)) :=
    ⟨⟨f₂, f₂, hf₂_inv, hf₂_inv⟩, fun i ↦ ⟨fun h ↦ by
      have h0 : Γ.1.combType.l₂ = 0 := congr_arg CombType.l₂ Γ.2.2
      rw [WeakLabeledGraph.combType_l₂] at h0
      have hp : 0 < (Γ.1.verts.filter fun u ↦ Γ.1.aEdge u = some u).card :=
        Finset.card_pos.mpr ⟨i.1 + 1, Finset.mem_filter.mpr
          ⟨hmem i, (hf₂ i).trans (congr_arg (fun k : Fin (6 * n) ↦ some (k.1 + 1)) h)⟩⟩; omega,
     hf₂_inv i⟩⟩
  let f₃ := fun i ↦ (silhouette_bEdge_exists Γ i).choose
  have hf₃ : ∀ i, Γ.1.bEdge (i.1 + 1) = some ((f₃ i).1 + 1) :=
    fun i ↦ (silhouette_bEdge_exists Γ i).choose_spec
  have hf₃_cube : ∀ i, f₃ (f₃ (f₃ i)) = i := fun i ↦ Fin.ext (by
    have := Option.some.inj ((Γ.1.bEdge_tri (hf₃ i) (hf₃ (f₃ i))).symm.trans (hf₃ (f₃ (f₃ i))))
    omega)
  let s₃ : ThreeCyclePerm (Fin (6 * n)) :=
    ⟨⟨f₃, fun i ↦ f₃ (f₃ i), hf₃_cube, hf₃_cube⟩, fun i ↦ ⟨fun h ↦ by
      have h0 : Γ.1.combType.l₃ = 0 := congr_arg CombType.l₃ Γ.2.2
      rw [WeakLabeledGraph.combType_l₃] at h0
      have hp : 0 < (Γ.1.verts.filter fun u ↦ Γ.1.bEdge u = some u).card :=
        Finset.card_pos.mpr ⟨i.1 + 1, Finset.mem_filter.mpr
          ⟨hmem i, (hf₃ i).trans (congr_arg (fun k : Fin (6 * n) ↦ some (k.1 + 1)) h)⟩⟩; omega,
     hf₃_cube i⟩⟩
  refine ⟨(s₂, s₃), ⟨⟨⟨0, by omega⟩⟩, fun u v ↦ ?_⟩⟩
  let toFin : ℕ → Fin (6 * n) := fun x ↦
    if h : 1 ≤ x ∧ x ≤ 6 * n then ⟨x - 1, by omega⟩ else ⟨0, by omega⟩
  have htf : ∀ i : Fin (6 * n), toFin (i.1 + 1) = i := fun i ↦ by
    have hi : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ 6 * n := ⟨by omega, by have := i.2; omega⟩
    ext; simp [toFin, hi]
  have hstep : ∀ {e : ℕ → Option ℕ} {f : Fin (6 * n) → Fin (6 * n)},
      (∀ i, e (i.1 + 1) = some ((f i).1 + 1)) → ∀ {b c : ℕ},
      b ∈ Finset.Icc 1 (6 * n) → c ∈ Finset.Icc 1 (6 * n) → e b = some c →
      f (toFin b) = toFin c := by
    intro e f hf b c hb hc h
    have hb' := Finset.mem_Icc.mp hb; have hc' := Finset.mem_Icc.mp hc
    have hs := hf ⟨b - 1, by omega⟩; rw [show b - 1 + 1 = b by omega, h] at hs
    exact Fin.ext (by have := Option.some.inj hs; simp [toFin, hb', hc']; omega)
  simpa [htf] using rtg_map toFin (fun b c hbc ↦ by
    rw [natAdj_iff] at hbc; rw [permPairAdj_iff]; rcases hbc with h | h | h
    · exact Or.inl (hstep hf₂ (hv ▸ (Γ.1.aEdge_mem h).1) (hv ▸ (Γ.1.aEdge_mem h).2) h)
    · exact Or.inr (Or.inl (hstep hf₃ (hv ▸ (Γ.1.bEdge_mem h).1) (hv ▸ (Γ.1.bEdge_mem h).2) h))
    · exact Or.inr (Or.inr (hstep hf₃ (hv ▸ (Γ.1.bEdge_mem h).1) (hv ▸ (Γ.1.bEdge_mem h).2) h)))
    (Γ.1.connected _ (hmem u) _ (hmem v))

private def silhouetteFromPair {n : ℕ} (hn : 1 ≤ n)
    (p : { p : FPFInvolution (Fin (6 * n)) × ThreeCyclePerm (Fin (6 * n)) //
        IsConnectedPair p.1.1 p.2.1 }) : LabeledCRGraph ⟨6 * n, 3 * n, 0, 0, 0⟩ := by
  classical
  rcases p with ⟨⟨s₂, s₃⟩, hconn⟩
  let Γ : WeakLabeledGraph :=
    { verts := Finset.Icc 1 (6 * n), verts_pos := fun _ hv ↦ (Finset.mem_Icc.mp hv).1
      verts_nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      aEdge := edgeOf s₂.1, bEdge := edgeOf s₃.1
      aEdge_mem := edgeOf_mem s₂.1, bEdge_mem := edgeOf_mem s₃.1
      aEdge_symm := fun {u v} h ↦ by
        rw [edgeOf] at h; split_ifs at h with hu; obtain rfl := Option.some.inj h
        rw [edgeOf_apply s₂.1, (s₂.2 _).2]; congr 1; dsimp; omega
      bEdge_inj := fun {u₁ u₂ v} h₁ h₂ ↦ by
        rw [edgeOf] at h₁ h₂; split_ifs at h₁ with hu₁; split_ifs at h₂ with hu₂
        have hv : (s₃.1 ⟨u₁ - 1, by omega⟩).1 = (s₃.1 ⟨u₂ - 1, by omega⟩).1 := by
          have := Option.some.inj (h₁.trans h₂.symm); omega
        have hfin := congr_arg Fin.val (s₃.1.injective (Fin.ext hv)); dsimp at hfin; omega
      bEdge_tri := fun {u v w} h₁ h₂ ↦ by
        rw [edgeOf] at h₁; split_ifs at h₁ with hu; obtain rfl := Option.some.inj h₁
        rw [edgeOf_apply s₃.1] at h₂; obtain rfl := Option.some.inj h₂
        rw [edgeOf_apply s₃.1, (s₃.2 _).2]; congr 1; dsimp; omega
      connected := fun u hu v hv ↦ by
        rw [Finset.mem_Icc] at hu hv
        simpa [show u - 1 + 1 = u by omega, show v - 1 + 1 = v by omega] using
          rtg_map (fun x : Fin (6 * n) ↦ x.1 + 1) (fun b c hbc ↦ by
            rw [natAdj_iff]; rw [permPairAdj_iff] at hbc; rcases hbc with h | h | h
            · exact Or.inl (by rw [edgeOf_apply s₂.1, h])
            · exact Or.inr (Or.inl (by rw [edgeOf_apply s₃.1, h]))
            · exact Or.inr (Or.inr (by rw [edgeOf_apply s₃.1, h])))
            (hconn.2 ⟨u - 1, by omega⟩ ⟨v - 1, by omega⟩)
      hasA := fun v hv ↦ by rw [Finset.mem_Icc] at hv; simp [edgeOf, hv]
      hasB := fun v hv ↦ by rw [Finset.mem_Icc] at hv; left; simp [edgeOf, hv] }
  have hcard : Γ.verts.card = 6 * n := by
    change (Finset.Icc 1 (6 * n)).card = 6 * n; rw [Nat.card_Icc]; omega
  have hl2 : Γ.combType.l₂ = 0 := by
    rw [WeakLabeledGraph.combType_l₂]; exact edgeOf_no_fixed fun i ↦ (s₂.2 i).1
  have hl3 : Γ.combType.l₃ = 0 := by
    rw [WeakLabeledGraph.combType_l₃]; exact edgeOf_no_fixed fun i ↦ (s₃.2 i).1
  have hk3 : Γ.combType.k₃ = 0 := by
    rw [WeakLabeledGraph.combType_k₃, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro _ _ ⟨w, _, hbv, hbw⟩; simp [Γ, edgeOf, Finset.mem_Icc.mp (Γ.bEdge_mem hbv).2] at hbw
  have hk2 : Γ.combType.k₂ = 3 * n := by have := Γ.two_mul_k₂_add_l₂; rw [hl2, hcard] at this; omega
  exact ⟨Γ, by rw [WeakLabeledGraph.isProperlyLabeled_iff, hcard],
    by ext <;> first | (rw [WeakLabeledGraph.combType_n]; exact hcard) | assumption⟩

/-- Bijection between properly labeled size-`6n` silhouette graphs and connected pairs
`(s₂, s₃) : FPFInvolution (Fin (6 * n)) × ThreeCyclePerm (Fin (6 * n))`. -/
noncomputable def silhouetteEquiv (n : ℕ) (hn : 1 ≤ n) :
    LabeledCRGraph ⟨6 * n, 3 * n, 0, 0, 0⟩ ≃
      { p : FPFInvolution (Fin (6 * n)) × ThreeCyclePerm (Fin (6 * n)) //
          IsConnectedPair p.1.1 p.2.1 } where
  toFun := silhouetteToPair hn
  invFun := silhouetteFromPair hn
  left_inv Γ := Subtype.ext <| WeakLabeledGraph.ext_on_verts (silhouette_verts Γ).symm
    (fun v hv ↦ by
      have hv' := Finset.mem_Icc.mp hv
      have heq : (⟨v - 1, by omega⟩ : Fin (6 * n)).1 + 1 = v := by dsimp; omega
      change edgeOf (silhouetteToPair hn Γ).1.1.1 v = Γ.1.aEdge v; rw [← heq, edgeOf_apply]
      exact (silhouette_aEdge_exists Γ ⟨v - 1, by omega⟩).choose_spec.symm)
    (fun v hv ↦ by
      have hv' := Finset.mem_Icc.mp hv
      have heq : (⟨v - 1, by omega⟩ : Fin (6 * n)).1 + 1 = v := by dsimp; omega
      change edgeOf (silhouetteToPair hn Γ).1.2.1 v = Γ.1.bEdge v; rw [← heq, edgeOf_apply]
      exact (silhouette_bEdge_exists Γ ⟨v - 1, by omega⟩).choose_spec.symm)
  right_inv := fun ⟨(s₂, s₃), hconn⟩ ↦ Subtype.ext <| Prod.ext
    (Subtype.ext <| Equiv.ext fun i ↦ Fin.ext <| by
      have h := (silhouette_aEdge_exists (silhouetteFromPair hn ⟨(s₂, s₃), hconn⟩) i).choose_spec
      change edgeOf s₂.1 (i.1 + 1) = _ at h; rw [edgeOf_apply s₂.1 i, Option.some.injEq] at h
      change ((silhouette_aEdge_exists (silhouetteFromPair hn ⟨(s₂, s₃), hconn⟩) i).choose).1 =
        (s₂.1 i).1; omega)
    (Subtype.ext <| Equiv.ext fun i ↦ Fin.ext <| by
      have h := (silhouette_bEdge_exists (silhouetteFromPair hn ⟨(s₂, s₃), hconn⟩) i).choose_spec
      change edgeOf s₃.1 (i.1 + 1) = _ at h; rw [edgeOf_apply s₃.1 i, Option.some.injEq] at h
      change ((silhouette_bEdge_exists (silhouetteFromPair hn ⟨(s₂, s₃), hconn⟩) i).choose).1 =
        (s₃.1 i).1; omega)

theorem sCount_silhouette_eq_natCard (n : ℕ) (hn : 1 ≤ n) :
    sCount ⟨6 * n, 3 * n, 0, 0, 0⟩ =
      Nat.card
        { p : FPFInvolution (Fin (6 * n)) × ThreeCyclePerm (Fin (6 * n)) //
            IsConnectedPair p.1.1 p.2.1 } := by
  rw [sCount_def, ← Nat.card_eq_fintype_card]; exact Nat.card_congr (silhouetteEquiv n hn)

private noncomputable def compOf {α : Type*} [Fintype α]
    (s₂ : FPFInvolution α) (s₃ : ThreeCyclePerm α) (a : α) : Finset α := by
  classical exact Finset.univ.filter (fun v ↦ Relation.ReflTransGen (PermPairAdj s₂.1 s₃.1) a v)

private lemma mem_compOf_iff {α : Type*} [Fintype α]
    (s₂ : FPFInvolution α) (s₃ : ThreeCyclePerm α) (a v : α) :
    v ∈ compOf s₂ s₃ a ↔ Relation.ReflTransGen (PermPairAdj s₂.1 s₃.1) a v := by
  classical simp [compOf]

private lemma six_dvd_card_compOf {α : Type*} [Fintype α]
    (s₂ : FPFInvolution α) (s₃ : ThreeCyclePerm α) (a : α) : 6 ∣ (compOf s₂ s₃ a).card := by
  have h2 : 2 ∣ (compOf s₂ s₃ a).card := by
    simpa [Fintype.card_coe] using two_dvd_card_of_fpfInvolution
      (fpfRestrictPred s₂ fun _ hv ↦ (mem_compOf_iff s₂ s₃ a _).mpr
        (((mem_compOf_iff s₂ s₃ a _).mp hv).tail (Or.inl rfl)))
  have h3 : 3 ∣ (compOf s₂ s₃ a).card := by
    simpa [Fintype.card_coe] using three_dvd_card_of_threeCyclePerm
      (threeCycleRestrictPred s₃ fun _ hv ↦ (mem_compOf_iff s₂ s₃ a _).mpr
        (((mem_compOf_iff s₂ s₃ a _).mp hv).tail (Or.inr (Or.inl rfl))))
  exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3

private def glueFPF {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α)
    (r₂ : FPFInvolution S) (c₂ : FPFInvolution (Sᶜ : Finset α)) : FPFInvolution α :=
  let f : α → α := fun x ↦
    if hx : x ∈ S then (r₂.1 ⟨x, hx⟩).1 else (c₂.1 ⟨x, Finset.mem_compl.mpr hx⟩).1
  have hf2 : ∀ x, f (f x) = x := fun x ↦ by
    by_cases hx : x ∈ S
    · simp only [f, hx, (r₂.1 ⟨x, hx⟩).2, ↓reduceDIte]; exact congr_arg Subtype.val (r₂.2 ⟨x, hx⟩).2
    · have hc := Finset.mem_compl.mpr hx
      simp only [f, hx, Finset.mem_compl.mp (c₂.1 ⟨x, hc⟩).2, ↓reduceDIte]
      exact congr_arg Subtype.val (c₂.2 ⟨x, hc⟩).2
  ⟨⟨f, f, hf2, hf2⟩, fun x ↦ ⟨by
    by_cases hx : x ∈ S <;> simp only [Equiv.coe_fn_mk, f, hx, ↓reduceDIte]
    · exact fun h ↦ (r₂.2 ⟨x, hx⟩).1 (Subtype.ext h)
    · exact fun h ↦ (c₂.2 ⟨x, Finset.mem_compl.mpr hx⟩).1 (Subtype.ext h), hf2 x⟩⟩

private def glueThreeCycle {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α)
    (r₃ : ThreeCyclePerm S) (c₃ : ThreeCyclePerm (Sᶜ : Finset α)) : ThreeCyclePerm α :=
  let f : α → α := fun x ↦
    if hx : x ∈ S then (r₃.1 ⟨x, hx⟩).1 else (c₃.1 ⟨x, Finset.mem_compl.mpr hx⟩).1
  have hf3 : ∀ x, f (f (f x)) = x := fun x ↦ by
    by_cases hx : x ∈ S
    · simp only [f, hx, (r₃.1 ⟨x, hx⟩).2, (r₃.1 (r₃.1 ⟨x, hx⟩)).2, ↓reduceDIte]
      exact congr_arg Subtype.val (r₃.2 ⟨x, hx⟩).2
    · have hc := Finset.mem_compl.mpr hx
      simp only [f, hx, Finset.mem_compl.mp (c₃.1 ⟨x, hc⟩).2,
        Finset.mem_compl.mp (c₃.1 (c₃.1 ⟨x, hc⟩)).2, ↓reduceDIte]
      exact congr_arg Subtype.val (c₃.2 ⟨x, hc⟩).2
  ⟨⟨f, fun x ↦ f (f x), hf3, hf3⟩, fun x ↦ ⟨by
    by_cases hx : x ∈ S <;> simp only [Equiv.coe_fn_mk, f, hx, ↓reduceDIte]
    · exact fun h ↦ (r₃.2 ⟨x, hx⟩).1 (Subtype.ext h)
    · exact fun h ↦ (c₃.2 ⟨x, Finset.mem_compl.mpr hx⟩).1 (Subtype.ext h), hf3 x⟩⟩

private lemma compOf_mem_closed {α : Type*} [Fintype α] [DecidableEq α] (s₂ : FPFInvolution α)
    (s₃ : ThreeCyclePerm α) {a : α} {S : Finset α} (hS : compOf s₂ s₃ a = S) :
    (∀ v, v ∈ S → s₂.1 v ∈ S) ∧ (∀ v, v ∈ S → s₃.1 v ∈ S) ∧
    (∀ v, v ∈ Sᶜ → s₂.1 v ∈ Sᶜ) ∧ (∀ v, v ∈ Sᶜ → s₃.1 v ∈ Sᶜ) := by
  have h2 : ∀ v, v ∈ S → s₂.1 v ∈ S := fun v hv ↦ hS ▸ (mem_compOf_iff s₂ s₃ a _).mpr
    (((mem_compOf_iff s₂ s₃ a v).mp (hS.symm ▸ hv)).tail (Or.inl rfl))
  have h3 : ∀ v, v ∈ S → s₃.1 v ∈ S := fun v hv ↦ hS ▸ (mem_compOf_iff s₂ s₃ a _).mpr
    (((mem_compOf_iff s₂ s₃ a v).mp (hS.symm ▸ hv)).tail (Or.inr (Or.inl rfl)))
  exact ⟨h2, h3,
    fun v hv ↦ Finset.mem_compl.mpr fun hm ↦ Finset.mem_compl.mp hv ((s₂.2 v).2 ▸ h2 _ hm),
    fun v hv ↦ Finset.mem_compl.mpr fun hm ↦ Finset.mem_compl.mp hv ((s₃.2 v).2 ▸ h3 _ (h3 _ hm))⟩

private noncomputable def compFiberEquiv {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (S : Finset α) (ha : a ∈ S) :
    { p : FPFInvolution α × ThreeCyclePerm α // compOf p.1 p.2 a = S } ≃
      { q : FPFInvolution S × ThreeCyclePerm S // IsConnectedPair q.1.1 q.2.1 } ×
        (FPFInvolution (Sᶜ : Finset α) × ThreeCyclePerm (Sᶜ : Finset α)) where
  toFun := fun ⟨(s₂, s₃), hS⟩ ↦
    (⟨(fpfRestrictPred s₂ (compOf_mem_closed s₂ s₃ hS).1,
       threeCycleRestrictPred s₃ (compOf_mem_closed s₂ s₃ hS).2.1),
      ⟨⟨⟨a, ha⟩⟩, fun u v ↦ by
        let toS : α → S := fun x ↦ if hx : x ∈ S then ⟨x, hx⟩ else ⟨a, ha⟩
        have hlift : ∀ x y : α, x ∈ S → Relation.ReflTransGen (PermPairAdj s₂.1 s₃.1) x y →
            Relation.ReflTransGen (PermPairAdj (fpfRestrictPred s₂ (compOf_mem_closed s₂ s₃ hS).1).1
              (threeCycleRestrictPred s₃ (compOf_mem_closed s₂ s₃ hS).2.1).1) (toS x) (toS y) := by
          intro x y hx hxy; induction hxy with
          | refl => exact .refl
          | @tail b c hxb hbc ih =>
            have hb : b ∈ S := hS ▸ (mem_compOf_iff s₂ s₃ a b).mpr
              (((mem_compOf_iff s₂ s₃ a x).mp (hS ▸ hx)).trans hxb)
            have hc : c ∈ S := hS ▸ (mem_compOf_iff s₂ s₃ a c).mpr
              ((((mem_compOf_iff s₂ s₃ a x).mp (hS ▸ hx)).trans hxb).tail hbc)
            refine ih.tail ?_; rw [permPairAdj_iff] at hbc ⊢; simp only [toS, hb, hc, ↓reduceDIte]
            exact hbc.elim (fun h ↦ Or.inl (Subtype.ext h))
              (fun h ↦ h.elim (fun h ↦ Or.inr (Or.inl (Subtype.ext h)))
                (fun h ↦ Or.inr (Or.inr (Subtype.ext h))))
        simpa [toS, u.2, v.2] using hlift u.1 v.1 u.2
          ((reflTransGen_symm_permPairAdj ((mem_compOf_iff s₂ s₃ a u.1).mp (hS ▸ u.2))).trans
            ((mem_compOf_iff s₂ s₃ a v.1).mp (hS ▸ v.2)))⟩⟩,
     (fpfRestrictPred s₂ (compOf_mem_closed s₂ s₃ hS).2.2.1,
      threeCycleRestrictPred s₃ (compOf_mem_closed s₂ s₃ hS).2.2.2))
  invFun := fun ⟨⟨(r₂, r₃), hconn⟩, (c₂, c₃)⟩ ↦
    ⟨(glueFPF S r₂ c₂, glueThreeCycle S r₃ c₃), by
      ext v; rw [mem_compOf_iff]; constructor
      · intro hp; have hcl : ∀ x y, Relation.ReflTransGen
            (PermPairAdj (glueFPF S r₂ c₂).1 (glueThreeCycle S r₃ c₃).1) x y → x ∈ S → y ∈ S := by
          intro x y hxy hx; induction hxy with
          | refl => exact hx
          | @tail b c _ hbc ih =>
            rw [permPairAdj_iff] at hbc; rcases hbc with h | h | h
            · rw [← h]; simp only [glueFPF, Equiv.coe_fn_mk, ih, ↓reduceDIte]; exact (r₂.1 _).2
            · rw [← h]; simp only [glueThreeCycle, Equiv.coe_fn_mk, ih, ↓reduceDIte]
              exact (r₃.1 _).2
            · by_contra hc; simp only [glueThreeCycle, Equiv.coe_fn_mk, hc, ↓reduceDIte] at h
              exact Finset.mem_compl.mp (c₃.1 ⟨c, Finset.mem_compl.mpr hc⟩).2 (h ▸ ih)
        exact hcl a v hp ha
      · intro hv
        have hg2 : ∀ b : S, (glueFPF S r₂ c₂).1 b.1 = (r₂.1 b).1 := fun b ↦ by
          simp only [glueFPF, Equiv.coe_fn_mk, b.2, ↓reduceDIte]
        have hg3 : ∀ b : S, (glueThreeCycle S r₃ c₃).1 b.1 = (r₃.1 b).1 := fun b ↦ by
          simp only [glueThreeCycle, Equiv.coe_fn_mk, b.2, ↓reduceDIte]
        exact rtg_map Subtype.val (fun b c hbc ↦ by
          rw [permPairAdj_iff] at hbc ⊢; rw [hg2, hg3, hg3]
          exact hbc.elim (fun h ↦ Or.inl (congr_arg Subtype.val h))
            (fun h ↦ h.elim (fun h ↦ Or.inr (Or.inl (congr_arg Subtype.val h)))
              (fun h ↦ Or.inr (Or.inr (congr_arg Subtype.val h))))) (hconn.2 ⟨a, ha⟩ ⟨v, hv⟩)⟩
  left_inv := fun ⟨(s₂, s₃), _⟩ ↦ Subtype.ext <| Prod.ext
    (Subtype.ext <| Equiv.ext fun x ↦ by dsimp only [glueFPF, Equiv.coe_fn_mk]; split_ifs <;> rfl)
    (Subtype.ext <| Equiv.ext fun x ↦ by
      dsimp only [glueThreeCycle, Equiv.coe_fn_mk]; split_ifs <;> rfl)
  right_inv := fun ⟨⟨(r₂, r₃), _⟩, (c₂, c₃)⟩ ↦ Prod.ext
    (Subtype.ext <| Prod.ext
      (Subtype.ext <| Equiv.ext fun ⟨_, _⟩ ↦ Subtype.ext <| by simp [glueFPF, fpfRestrictPred])
      (Subtype.ext <| Equiv.ext fun ⟨_, _⟩ ↦ Subtype.ext <| by
        simp [glueThreeCycle, threeCycleRestrictPred]))
    (Prod.ext
      (Subtype.ext <| Equiv.ext fun ⟨_, hx⟩ ↦ Subtype.ext <| by
        simp [glueFPF, fpfRestrictPred, Finset.mem_compl.mp hx])
      (Subtype.ext <| Equiv.ext fun ⟨_, hx⟩ ↦ Subtype.ext <| by
        simp [glueThreeCycle, threeCycleRestrictPred, Finset.mem_compl.mp hx]))

/-- **Proposition 4.7 (Repaired)**: the number $s(6n, 3n, 0, 0, 0)$ of size-$6n$ properly
labeled silhouette graphs satisfies the recurrence with the binomial factor $\binom{6n-1}{6m}$. -/
theorem prop_counting_silhouettes (n : ℕ) (hn : 1 ≤ n) :
    sCount ⟨6 * n, 3 * n, 0, 0, 0⟩ +
      ∑ m ∈ Finset.Icc 1 (n - 1),
        Nat.choose (6 * n - 1) (6 * m) * t2 (3 * m) * t3 (2 * m) *
          sCount ⟨6 * (n - m), 3 * (n - m), 0, 0, 0⟩ =
      t2 (3 * n) * t3 (2 * n) := by
  classical
  let a₀ : Fin (6 * n) := ⟨0, by omega⟩
  let ValidS := { S : Finset (Fin (6 * n)) // a₀ ∈ S ∧ 6 ∣ S.card }
  have htotal : Fintype.card (FPFInvolution (Fin (6 * n)) × ThreeCyclePerm (Fin (6 * n))) =
      t2 (3 * n) * t3 (2 * n) := by
    rw [Fintype.card_prod,
      card_fpfInvolution_of_card (n := 3 * n) (by rw [Fintype.card_fin]; omega),
      card_threeCyclePerm_of_card (n := 2 * n) (by rw [Fintype.card_fin]; omega)]
  have hpart : Fintype.card (FPFInvolution (Fin (6 * n)) × ThreeCyclePerm (Fin (6 * n))) =
      ∑ S : ValidS, Fintype.card { p : FPFInvolution (Fin (6 * n)) ×
          ThreeCyclePerm (Fin (6 * n)) // compOf p.1 p.2 a₀ = S.1 } := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr
      ⟨fun p ↦ ⟨⟨compOf p.1 p.2 a₀, (mem_compOf_iff _ _ _ _).mpr .refl,
          six_dvd_card_compOf p.1 p.2 a₀⟩, ⟨p, rfl⟩⟩,
       fun q ↦ q.2.1, fun _ ↦ rfl, fun ⟨⟨_, _, _⟩, ⟨_, hp⟩⟩ ↦ by cases hp; rfl⟩
  have hfib_card : ∀ (k : ℕ) (_hk1 : 1 ≤ k) (_hkn : k ≤ n) (S : Finset (Fin (6 * n)))
      (ha : a₀ ∈ S) (hcard : S.card = 6 * k),
      Fintype.card { p : FPFInvolution (Fin (6 * n)) × ThreeCyclePerm (Fin (6 * n)) //
          compOf p.1 p.2 a₀ = S } =
        sCount ⟨6 * k, 3 * k, 0, 0, 0⟩ * (t2 (3 * (n - k)) * t3 (2 * (n - k))) := by
    intro k hk1 _ S ha hcard
    rw [Fintype.card_congr (compFiberEquiv a₀ S ha), Fintype.card_prod, Fintype.card_prod]
    have hScard : Fintype.card S = 6 * k := by rw [Fintype.card_coe, hcard]
    have hCcard : Fintype.card (Sᶜ : Finset (Fin (6 * n))) = 6 * (n - k) := by
      rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hcard]; omega
    have h1 : Fintype.card { q : FPFInvolution S × ThreeCyclePerm S //
        IsConnectedPair q.1.1 q.2.1 } = sCount ⟨6 * k, 3 * k, 0, 0, 0⟩ := by
      rw [← Nat.card_eq_fintype_card, sCount_silhouette_eq_natCard k hk1]
      exact Nat.card_congr (connectedPairCongr (Fintype.equivFinOfCardEq hScard))
    rw [h1, card_fpfInvolution_of_card (n := 3 * (n - k)) (by rw [hCcard]; omega),
      card_threeCyclePerm_of_card (n := 2 * (n - k)) (by rw [hCcard]; omega)]
  have hgroup : (∑ S : ValidS, Fintype.card { p : FPFInvolution (Fin (6 * n)) ×
        ThreeCyclePerm (Fin (6 * n)) // compOf p.1 p.2 a₀ = S.1 }) =
      ∑ k ∈ Finset.Icc 1 n, Nat.choose (6 * n - 1) (6 * k - 1) *
          (sCount ⟨6 * k, 3 * k, 0, 0, 0⟩ * (t2 (3 * (n - k)) * t3 (2 * (n - k)))) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 n) (g := fun S : ValidS ↦ S.1.card / 6)
      (fun ⟨S, ha, ⟨k, hk⟩⟩ _ ↦ by
        have := Finset.card_pos.mpr ⟨a₀, ha⟩
        have : S.card ≤ 6 * n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
        rw [Finset.mem_Icc]; dsimp only; omega)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
    rw [Finset.sum_congr rfl (fun S hS ↦ hfib_card k hk.1 hk.2 S.1 S.2.1 (by
          have := (Finset.mem_filter.mp hS).2; rcases S.2.2 with ⟨j, hj⟩; omega)),
      Finset.sum_const, smul_eq_mul]; congr 1
    have hcf : (Finset.univ.filter (fun S : ValidS ↦ S.1.card / 6 = k)).card =
        ((Finset.univ.erase a₀).powersetCard (6 * k - 1)).card :=
      Finset.card_bij (fun S _ ↦ S.1.erase a₀)
        (fun S hS ↦ Finset.mem_powersetCard.mpr
          ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩,
           by have := (Finset.mem_filter.mp hS).2; rcases S.2.2 with ⟨j, hj⟩
              rw [Finset.card_erase_of_mem S.2.1]; omega⟩)
        (fun S₁ _ S₂ _ hEq ↦
          Subtype.ext (by rw [← Finset.insert_erase S₁.2.1, ← Finset.insert_erase S₂.2.1, hEq]))
        (fun T hT ↦ by
          rw [Finset.mem_powersetCard] at hT
          have haT : a₀ ∉ T := fun h ↦ (Finset.mem_erase.mp (hT.1 h)).1 rfl
          have hins : (insert a₀ T).card = 6 * k := by
            rw [Finset.card_insert_of_notMem haT, hT.2]; omega
          exact ⟨⟨insert a₀ T, Finset.mem_insert_self a₀ T, ⟨k, hins⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change (insert a₀ T).card / 6 = k; omega⟩,
            Finset.erase_insert haT⟩)
    rw [hcf, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ a₀),
      Finset.card_univ, Fintype.card_fin]
  rw [← htotal, hpart, hgroup,
    show Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) from by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  simp only [Nat.choose_self, Nat.sub_self, mul_zero, t2_zero, t3_zero, one_mul, mul_one]; congr 1
  refine Finset.sum_bij (fun k _ ↦ n - k)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
    (fun _ hk₁ _ hk₂ hEq ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
    (fun m hm ↦ by rw [Finset.mem_Icc] at hm
                   exact ⟨n - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      have hsymm : Nat.choose (6 * n - 1) (6 * k) = Nat.choose (6 * n - 1) (6 * (n - k) - 1) := by
        rw [← Nat.choose_symm (by omega : 6 * k ≤ 6 * n - 1)]; congr 1; omega
      rw [hsymm, show n - (n - k) = k by omega]; ring)

/-- Subtraction form of repaired Proposition 4.7. -/
theorem prop_counting_silhouettes_sub (n : ℕ) (hn : 1 ≤ n) :
    sCount ⟨6 * n, 3 * n, 0, 0, 0⟩ =
      t2 (3 * n) * t3 (2 * n) -
        ∑ m ∈ Finset.Icc 1 (n - 1),
          Nat.choose (6 * n - 1) (6 * m) * t2 (3 * m) * t3 (2 * m) *
            sCount ⟨6 * (n - m), 3 * (n - m), 0, 0, 0⟩ := by
  have h := prop_counting_silhouettes n hn; omega

/-- Exact count of size-6 properly labeled silhouette graphs: $s(6, 3, 0, 0, 0) = 600$. -/
theorem sCount_six : sCount ⟨6, 3, 0, 0, 0⟩ = 600 := by
  have h := prop_counting_silhouettes 1 le_rfl
  simpa [show t2 3 = 15 by norm_num [t2_succ, t2_zero],
    show t3 2 = 40 by norm_num [t3_succ, t3_zero]] using h

/-- Exact count of size-12 properly labeled silhouette graphs:
$s(12, 6, 0, 0, 0) = 2395008000$. -/
theorem sCount_twelve : sCount ⟨12, 6, 0, 0, 0⟩ = 2395008000 := by
  have h := prop_counting_silhouettes 2 (by omega)
  rw [show Finset.Icc 1 (2 - 1) = {1} from by decide, Finset.sum_singleton] at h
  have hch : Nat.choose 11 6 = 462 := by
    rw [Nat.choose_eq_factorial_div_factorial (by omega)]; norm_num [Nat.factorial]
  simp only [show 6 * 2 = 12 by omega, show 3 * 2 = 6 by omega, show 2 * 2 = 4 by omega,
    show 2 - 1 = 1 by omega, mul_one, sCount_six, hch,
    show t2 3 = 15 by norm_num [t2_succ, t2_zero], show t3 2 = 40 by norm_num [t3_succ, t3_zero],
    show t2 6 = 10395 by norm_num [t2_succ, t2_zero],
    show t3 4 = 246400 by norm_num [t3_succ, t3_zero]] at h
  linarith

/-- Counterexample at $n = 2$ to the un-repaired recurrence of Proposition 4.7 in
`arXiv:2310.18923v2` (which omits the binomial factor $\binom{6n-1}{6m}$). -/
theorem prop_counting_silhouettes_unrepaired_counterexample :
    sCount ⟨12, 6, 0, 0, 0⟩ ≠ t2 6 * t3 4 - t2 3 * t3 2 * sCount ⟨6, 3, 0, 0, 0⟩ := by
  rw [sCount_twelve, sCount_six, show t2 3 = 15 by norm_num [t2_succ, t2_zero],
    show t3 2 = 40 by norm_num [t3_succ, t3_zero], show t2 6 = 10395 by norm_num [t2_succ, t2_zero],
    show t3 4 = 246400 by norm_num [t3_succ, t3_zero]]; norm_num

/-! ### Part 3: Algorithm 1 (`rsilh`) — Uniform Random Silhouette Graphs -/

/-- Canonical fixed-point-free involution `(0 1)(2 3)⋯(2m-2 2m-1)` on `Fin (2 * m)`. -/
def canonicalFPF (m : ℕ) : FPFInvolution (Fin (2 * m)) :=
  fpfInvolutionCongr (finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2)))
    ⟨⟨fun p ↦ (p.1, p.2 + 1), fun p ↦ (p.1, p.2 + 1),
      fun ⟨_, j⟩ ↦ Prod.ext rfl (by dsimp; fin_cases j <;> decide),
      fun ⟨_, j⟩ ↦ Prod.ext rfl (by dsimp; fin_cases j <;> decide)⟩,
     fun ⟨_, j⟩ ↦ ⟨fun h ↦ by have := congr_arg Prod.snd h; fin_cases j <;> simp at this,
       Prod.ext rfl (by dsimp; fin_cases j <;> decide)⟩⟩

/-- Canonical 3-cycle permutation `(0 1 2)(3 4 5)⋯(3m-3 3m-2 3m-1)` on `Fin (3 * m)`. -/
def canonicalThreeCycle (m : ℕ) : ThreeCyclePerm (Fin (3 * m)) :=
  threeCyclePermCongr (finProdFinEquiv.trans (finCongr (Nat.mul_comm m 3)))
    ⟨⟨fun p ↦ (p.1, p.2 + 1), fun p ↦ (p.1, p.2 - 1), fun _ ↦ by simp, fun _ ↦ by simp⟩,
     fun ⟨_, j⟩ ↦ ⟨fun h ↦ by have := congr_arg Prod.snd h; fin_cases j <;> simp at this,
       Prod.ext rfl (by dsimp; fin_cases j <;> decide)⟩⟩

/-- Explicit connected silhouette pair `(s₂, s₃)` on `Fin (6 * n)` for every `n ≥ 1`. -/
def canonicalConnectedPair (n : ℕ) (hn : 1 ≤ n) :
    { p : FPFInvolution (Fin (6 * n)) × ThreeCyclePerm (Fin (6 * n)) //
        IsConnectedPair p.1.1 p.2.1 } := by
  have : NeZero (2 * n) := ⟨by omega⟩
  let s₃P : ThreeCyclePerm (Fin (2 * n) × Fin 3) :=
    ⟨⟨fun p ↦ (p.1, p.2 + 1), fun p ↦ (p.1, p.2 - 1), fun _ ↦ by simp, fun _ ↦ by simp⟩,
     fun ⟨_, j⟩ ↦ ⟨fun h ↦ by have := congr_arg Prod.snd h; fin_cases j <;> simp at this,
       Prod.ext rfl (by dsimp; fin_cases j <;> decide)⟩⟩
  let f₂P : Fin (2 * n) × Fin 3 → Fin (2 * n) × Fin 3 := fun p ↦ match p.2 with
    | ⟨0, _⟩ => (p.1 - 1, 2) | ⟨1, _⟩ => ((canonicalFPF n).1 p.1, 1) | ⟨2, _⟩ => (p.1 + 1, 0)
  have hf₂P_inv : ∀ p, f₂P (f₂P p) = p := fun ⟨k, j⟩ ↦ by
    fin_cases j
    · exact Prod.ext (sub_add_cancel k 1) rfl
    · exact Prod.ext ((canonicalFPF n).2 k).2 rfl
    · exact Prod.ext (add_sub_cancel_right k 1) rfl
  let s₂P : FPFInvolution (Fin (2 * n) × Fin 3) :=
    ⟨⟨f₂P, f₂P, hf₂P_inv, hf₂P_inv⟩, fun ⟨k, j⟩ ↦ ⟨by
      fin_cases j
      · exact fun h ↦ absurd (congr_arg Prod.snd h) (by change (2 : Fin 3) ≠ 0; decide)
      · exact fun h ↦ ((canonicalFPF n).2 k).1 (congr_arg Prod.fst h)
      · exact fun h ↦ absurd (congr_arg Prod.snd h) (by change (0 : Fin 3) ≠ 2; decide),
      hf₂P_inv (k, j)⟩⟩
  have hreach0 : ∀ k : ℕ,
      Relation.ReflTransGen (PermPairAdj s₂P.1 s₃P.1) (0, 0) (Fin.ofNat (2 * n) k, 0) := by
    intro k; induction k with
    | zero => exact .refl
    | succ k ih =>
      have h1 : PermPairAdj s₂P.1 s₃P.1 (Fin.ofNat (2 * n) k, 0) (Fin.ofNat (2 * n) k, 2) :=
        Or.inr (Or.inr rfl)
      have h2 : PermPairAdj s₂P.1 s₃P.1
          (Fin.ofNat (2 * n) k, 2) (Fin.ofNat (2 * n) (k + 1), 0) := Or.inl <| by
        change (Fin.ofNat (2 * n) k + 1, (0 : Fin 3)) = (Fin.ofNat (2 * n) (k + 1), 0)
        exact Prod.ext (by ext; simp [Fin.val_add]) rfl
      exact (ih.tail h1).tail h2
  have hreach : ∀ p : Fin (2 * n) × Fin 3,
      Relation.ReflTransGen (PermPairAdj s₂P.1 s₃P.1) (0, 0) p := fun ⟨k, j⟩ ↦ by
    have hk : Relation.ReflTransGen (PermPairAdj s₂P.1 s₃P.1) (0, 0) (k, 0) := by
      simpa using hreach0 k.1
    fin_cases j
    · exact hk
    · exact hk.tail (Or.inr (Or.inl rfl))
    · exact hk.tail (Or.inr (Or.inr rfl))
  exact connectedPairCongr (finProdFinEquiv.trans (finCongr (by omega)))
    ⟨(s₂P, s₃P), ⟨⟨(0, 0)⟩, fun u v ↦ (reflTransGen_symm_permPairAdj (hreach u)).trans (hreach v)⟩⟩

theorem nonempty_labeledCRGraph_silhouette (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (LabeledCRGraph ⟨6 * n, 3 * n, 0, 0, 0⟩) :=
  ⟨(silhouetteEquiv n hn).symm (canonicalConnectedPair n hn)⟩

theorem sCount_silhouette_pos (n : ℕ) (hn : 1 ≤ n) : 0 < sCount ⟨6 * n, 3 * n, 0, 0, 0⟩ := by
  rw [sCount_def]; exact Fintype.card_pos_iff.mpr (nonempty_labeledCRGraph_silhouette n hn)

/-- Conjugating a fixed permutation `s` by a uniformly random permutation `t`. -/
noncomputable def shufflePerm {α : Type*} [Fintype α] [DecidableEq α] (s : Equiv.Perm α) :
    PMF (Equiv.Perm α) :=
  (PMF.uniformFintype (Equiv.Perm α)).map (fun t ↦ t⁻¹ * s * t)

theorem shufflePerm_def {α : Type*} [Fintype α] [DecidableEq α] (s : Equiv.Perm α) :
    shufflePerm s = (PMF.uniformFintype (Equiv.Perm α)).map (fun t ↦ t⁻¹ * s * t) := by rfl

/-- Any two fixed-point-free involutions on a finite type are conjugate in `Equiv.Perm α`. -/
theorem fpfInvolution_isConj {α : Type*} [Finite α]
    (s₁ s₂ : FPFInvolution α) : ∃ t : Equiv.Perm α, t⁻¹ * s₁.1 * t = s₂.1 := by
  classical
  have := Fintype.ofFinite α
  have h1 := (cycleType_eq_replicate_of_prime Nat.prime_two (fun x ↦ (s₁.2 x).1)
    (by ext x; simp [sq, (s₁.2 x).2])).1
  have h2 := (cycleType_eq_replicate_of_prime Nat.prime_two (fun x ↦ (s₂.2 x).1)
    (by ext x; simp [sq, (s₂.2 x).2])).1
  obtain ⟨c, hc⟩ := isConj_iff.mp (Equiv.Perm.isConj_of_cycleType_eq (h1.trans h2.symm))
  exact ⟨c⁻¹, by simpa [inv_inv] using hc⟩

/-- Any two 3-cycle permutations on a finite type are conjugate in `Equiv.Perm α`. -/
theorem threeCyclePerm_isConj {α : Type*} [Finite α]
    (s₁ s₂ : ThreeCyclePerm α) : ∃ t : Equiv.Perm α, t⁻¹ * s₁.1 * t = s₂.1 := by
  classical
  have := Fintype.ofFinite α
  have h1 := (cycleType_eq_replicate_of_prime Nat.prime_three (fun x ↦ (s₁.2 x).1)
    (by ext x; simp [pow_succ, (s₁.2 x).2])).1
  have h2 := (cycleType_eq_replicate_of_prime Nat.prime_three (fun x ↦ (s₂.2 x).1)
    (by ext x; simp [pow_succ, (s₂.2 x).2])).1
  obtain ⟨c, hc⟩ := isConj_iff.mp (Equiv.Perm.isConj_of_cycleType_eq (h1.trans h2.symm))
  exact ⟨c⁻¹, by simpa [inv_inv] using hc⟩

private lemma map_uniformFintype_subtype_apply {α : Type*} {P : α → Prop}
    [DecidablePred P] [Fintype { x : α // P x }] [Nonempty { x : α // P x }] (g : α) :
    ((PMF.uniformFintype { x : α // P x }).map Subtype.val) g =
      if P g then (Fintype.card { x : α // P x } : ℝ≥0∞)⁻¹ else 0 := by
  rw [PMF.map_apply, tsum_fintype]; by_cases hg : P g
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hg h),
      Finset.sum_eq_single (⟨g, hg⟩ : { x : α // P x })
        (fun x _ hx ↦ by simp [show g ≠ x.1 from fun h ↦ hx (Subtype.ext h.symm)])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [PMF.uniformFintype_apply]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hg)]
    exact Finset.sum_eq_zero fun x _ ↦ by simp [show g ≠ x.1 from fun h ↦ hg (h ▸ x.2)]

private lemma shufflePerm_eq_uniform_subtype {α : Type*} [Fintype α] [DecidableEq α]
    {P : Equiv.Perm α → Prop} [Fintype { g : Equiv.Perm α // P g }]
    (s : { g : Equiv.Perm α // P g }) (hclosed : ∀ t : Equiv.Perm α, P (t⁻¹ * s.1 * t))
    (htrans : ∀ g : { g : Equiv.Perm α // P g }, ∃ t : Equiv.Perm α, t⁻¹ * s.1 * t = g.1) :
    let _ : Nonempty { g : Equiv.Perm α // P g } := ⟨s⟩
    shufflePerm s.1 = (PMF.uniformFintype { g : Equiv.Perm α // P g }).map Subtype.val := by
  classical
  have : Nonempty { g : Equiv.Perm α // P g } := ⟨s⟩
  let stabCard := (Finset.univ.filter (fun t : Equiv.Perm α ↦ t⁻¹ * s.1 * t = s.1)).card
  have hfib : ∀ g : { g : Equiv.Perm α // P g },
      (Finset.univ.filter (fun t : Equiv.Perm α ↦ t⁻¹ * s.1 * t = g.1)).card = stabCard := by
    intro g; obtain ⟨u, hu⟩ := htrans g
    refine Finset.card_bij (fun t _ ↦ t * u⁻¹)
      (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      (fun _ _ _ _ h ↦ mul_right_cancel h) (fun t ht ↦ ⟨t * u, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by
          have ht' : t⁻¹ * s.1 * t = s.1 := (Finset.mem_filter.mp ht).2
          calc (t * u)⁻¹ * s.1 * (t * u) = u⁻¹ * (t⁻¹ * s.1 * t) * u := by group
            _ = g.1 := by rw [ht', hu]⟩, by group⟩)
    have ht' : t⁻¹ * s.1 * t = g.1 := (Finset.mem_filter.mp ht).2
    calc (t * u⁻¹)⁻¹ * s.1 * (t * u⁻¹) = u * (t⁻¹ * s.1 * t) * u⁻¹ := by group
      _ = u * (u⁻¹ * s.1 * u) * u⁻¹ := by rw [ht', ← hu]
      _ = s.1 := by group
  have hstab_pos : 0 < stabCard :=
    Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, by simp⟩⟩
  have hcard_mul : Fintype.card { g : Equiv.Perm α // P g } * stabCard =
      Fintype.card (Equiv.Perm α) := by
    have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Equiv.Perm α)))
      (t := (Finset.univ : Finset { g : Equiv.Perm α // P g }))
      (f := fun t ↦ (⟨t⁻¹ * s.1 * t, hclosed t⟩ : { g : Equiv.Perm α // P g }))
      (fun _ _ ↦ Finset.mem_univ _)
    have hfe : ∀ g : { g : Equiv.Perm α // P g }, (Finset.univ.filter fun t : Equiv.Perm α ↦
        (⟨t⁻¹ * s.1 * t, hclosed t⟩ : { g : Equiv.Perm α // P g }) = g).card = stabCard :=
      fun g ↦ (congr_arg Finset.card (by ext t; simp [Subtype.ext_iff])).trans (hfib g)
    simp only [Finset.card_univ, hfe, Finset.sum_const, smul_eq_mul] at hsum; exact hsum.symm
  ext g; rw [shufflePerm_def, PMF.map_apply, tsum_fintype, map_uniformFintype_subtype_apply]
  by_cases hg : P g
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hg h)]
    trans ∑ _ ∈ Finset.univ.filter (fun t : Equiv.Perm α ↦ t⁻¹ * s.1 * t = g),
        (Fintype.card (Equiv.Perm α) : ℝ≥0∞)⁻¹
    · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases h : t⁻¹ * s.1 * t = g <;> simp [h, Ne.symm, PMF.uniformFintype_apply]
    · rw [Finset.sum_const, nsmul_eq_mul, hfib ⟨g, hg⟩, ← hcard_mul, Nat.cast_mul,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (Or.inl (ENNReal.natCast_ne_top _)),
        mul_comm ((Fintype.card { g : Equiv.Perm α // P g } : ℝ≥0∞)⁻¹), ← mul_assoc,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega))
          (ENNReal.natCast_ne_top _), one_mul]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hg)]
    exact Finset.sum_eq_zero fun t _ ↦ by
      simp [show g ≠ t⁻¹ * s.1 * t from fun h ↦ hg (h ▸ hclosed t)]

private lemma shufflePerm_fpf {α : Type*} [Fintype α] [DecidableEq α] [Fintype (FPFInvolution α)]
    (s : FPFInvolution α) :
    let _ : Nonempty (FPFInvolution α) := ⟨s⟩
    shufflePerm s.1 = (PMF.uniformFintype (FPFInvolution α)).map Subtype.val :=
  shufflePerm_eq_uniform_subtype s (fun t x ↦
    ⟨fun h ↦ (s.2 (t x)).1 (by simpa [Equiv.Perm.mul_apply] using congr_arg t h),
     by simp [Equiv.Perm.mul_apply, (s.2 (t x)).2]⟩) (fpfInvolution_isConj s)

private lemma shufflePerm_threeCycle {α : Type*} [Fintype α] [DecidableEq α]
    [Fintype (ThreeCyclePerm α)] (s : ThreeCyclePerm α) :
    let _ : Nonempty (ThreeCyclePerm α) := ⟨s⟩
    shufflePerm s.1 = (PMF.uniformFintype (ThreeCyclePerm α)).map Subtype.val :=
  shufflePerm_eq_uniform_subtype s (fun t x ↦
    ⟨fun h ↦ (s.2 (t x)).1 (by simpa [Equiv.Perm.mul_apply] using congr_arg t h),
     by simp [Equiv.Perm.mul_apply, (s.2 (t x)).2]⟩) (threeCyclePerm_isConj s)

/-- `shufflePerm (canonicalFPF m).1` is uniform on `FPFInvolution (Fin (2 * m))`. -/
theorem shufflePerm_canonicalFPF (m : ℕ) :
    let _ : Nonempty (FPFInvolution (Fin (2 * m))) := ⟨canonicalFPF m⟩
    shufflePerm (canonicalFPF m).1 =
      (PMF.uniformFintype (FPFInvolution (Fin (2 * m)))).map Subtype.val :=
  shufflePerm_fpf (canonicalFPF m)

/-- `shufflePerm (canonicalThreeCycle m).1` is uniform on `ThreeCyclePerm (Fin (3 * m))`. -/
theorem shufflePerm_canonicalThreeCycle (m : ℕ) :
    let _ : Nonempty (ThreeCyclePerm (Fin (3 * m))) := ⟨canonicalThreeCycle m⟩
    shufflePerm (canonicalThreeCycle m).1 =
      (PMF.uniformFintype (ThreeCyclePerm (Fin (3 * m)))).map Subtype.val :=
  shufflePerm_threeCycle (canonicalThreeCycle m)

private def canonicalFPF6 (n : ℕ) : FPFInvolution (Fin (6 * n)) :=
  fpfInvolutionCongr (finCongr (by omega : 2 * (3 * n) = 6 * n)) (canonicalFPF (3 * n))

private def canonicalThreeCycle6 (n : ℕ) : ThreeCyclePerm (Fin (6 * n)) :=
  threeCyclePermCongr (finCongr (by omega : 3 * (2 * n) = 6 * n)) (canonicalThreeCycle (2 * n))

private noncomputable def rawRsilhPMF (n : ℕ) :
    PMF (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin (6 * n))) :=
  (shufflePerm (canonicalFPF6 n).1).prod (shufflePerm (canonicalThreeCycle6 n).1)

private lemma rawRsilhPMF_apply (n : ℕ)
    (p : Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin (6 * n))) :
    rawRsilhPMF n p =
      if (∀ x, p.1 x ≠ x ∧ p.1 (p.1 x) = x) ∧ (∀ x, p.2 x ≠ x ∧ p.2 (p.2 (p.2 x)) = x) then
        ((t2 (3 * n) * t3 (2 * n) : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  have : Nonempty (FPFInvolution (Fin (6 * n))) := ⟨canonicalFPF6 n⟩
  have : Nonempty (ThreeCyclePerm (Fin (6 * n))) := ⟨canonicalThreeCycle6 n⟩
  have hc2 : Fintype.card (FPFInvolution (Fin (6 * n))) = t2 (3 * n) :=
    card_fpfInvolution_of_card (by rw [Fintype.card_fin]; omega)
  have hc3 : Fintype.card (ThreeCyclePerm (Fin (6 * n))) = t3 (2 * n) :=
    card_threeCyclePerm_of_card (by rw [Fintype.card_fin]; omega)
  rw [rawRsilhPMF, PMF.prod_apply, shufflePerm_fpf (canonicalFPF6 n),
    shufflePerm_threeCycle (canonicalThreeCycle6 n),
    map_uniformFintype_subtype_apply, map_uniformFintype_subtype_apply]
  change (if ∀ x, p.1 x ≠ x ∧ p.1 (p.1 x) = x then
      (Fintype.card (FPFInvolution (Fin (6 * n))) : ℝ≥0∞)⁻¹ else 0) *
    (if ∀ x, p.2 x ≠ x ∧ p.2 (p.2 (p.2 x)) = x then
      (Fintype.card (ThreeCyclePerm (Fin (6 * n))) : ℝ≥0∞)⁻¹ else 0) = _
  rw [hc2, hc3]; split_ifs <;> first
    | (exfalso; tauto) | simp only [mul_zero] | simp only [zero_mul]
    | (rw [Nat.cast_mul, ENNReal.mul_inv
        (Or.inl (Nat.cast_ne_zero.mpr (by rw [← hc2]; exact Fintype.card_ne_zero)))
        (Or.inl (ENNReal.natCast_ne_top _))])

private lemma rawRsilhPMF_connected_witness (n : ℕ) (hn : 1 ≤ n) :
    ∃ p ∈ { p : Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin (6 * n)) | IsConnectedPair p.1 p.2 },
      p ∈ (rawRsilhPMF n).support := by
  let w := canonicalConnectedPair n hn
  refine ⟨(w.1.1.1, w.1.2.1), w.2, ?_⟩
  rw [PMF.mem_support_iff, rawRsilhPMF_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨w.1.1.2, w.1.2.2⟩ h)]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- **Algorithm 1 (`rsilh`)**: draw independent shuffled permutations `(s₂, s₃)`, condition on
connectivity of the resulting silhouette graph, and output the corresponding `LabeledCRGraph`. -/
noncomputable def rsilhPMF (n : ℕ) (hn : 1 ≤ n) :
    PMF (LabeledCRGraph ⟨6 * n, 3 * n, 0, 0, 0⟩) := by
  classical
  exact ((rawRsilhPMF n).filter
      { p : Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin (6 * n)) | IsConnectedPair p.1 p.2 }
      (rawRsilhPMF_connected_witness n hn)).map fun p ↦
    if h : (∀ x, p.1 x ≠ x ∧ p.1 (p.1 x) = x) ∧
        (∀ x, p.2 x ≠ x ∧ p.2 (p.2 (p.2 x)) = x) ∧ IsConnectedPair p.1 p.2 then
      (silhouetteEquiv n hn).symm ⟨(⟨p.1, h.1⟩, ⟨p.2, h.2.1⟩), h.2.2⟩
    else (silhouetteEquiv n hn).symm (canonicalConnectedPair n hn)

private lemma filter_map_uniform {α β : Type*} [Finite α] [Fintype β] [Nonempty β]
    (p : PMF α) (f : α → β) (S : Set α) (hS : ∃ a ∈ S, a ∈ p.support)
    (c : ℝ≥0∞) (hc0 : c ≠ 0) (hcT : c ≠ ⊤) (hp : ∀ a ∈ S, p a = c ∨ p a = 0)
    (hbij : ∀ b : β, ∃! a : α, a ∈ S ∧ p a = c ∧ f a = b) :
    (p.filter S hS).map f = PMF.uniformFintype β := by
  classical
  have := Fintype.ofFinite α
  let good := Finset.univ.filter fun a : α ↦ a ∈ S ∧ p a = c
  have hZ : (∑' a, S.indicator p a) = (Fintype.card β : ℝ≥0∞) * c := by
    rw [tsum_fintype]
    have h1 : (∑ a, S.indicator p a) = ∑ _ ∈ good, c := by
      rw [← Finset.sum_filter_of_ne (p := fun a : α ↦ a ∈ S ∧ p a = c)]
      · exact Finset.sum_congr rfl fun a ha ↦ by
          have ha' := (Finset.mem_filter.mp ha).2; rw [Set.indicator_of_mem ha'.1, ha'.2]
      · intro a _ hne; by_cases ha : a ∈ S
        · rw [Set.indicator_of_mem ha] at hne; exact ⟨ha, (hp a ha).resolve_right hne⟩
        · rw [Set.indicator_of_notMem ha] at hne; exact absurd rfl hne
    have hcard : good.card = Fintype.card β :=
      Finset.card_bij (fun a _ ↦ f a) (fun _ _ ↦ Finset.mem_univ _)
        (fun a₁ ha₁ a₂ ha₂ hEq ↦ by
          have h1 := (Finset.mem_filter.mp ha₁).2; have h2 := (Finset.mem_filter.mp ha₂).2
          obtain ⟨_, _, hu⟩ := hbij (f a₁)
          exact (hu a₁ ⟨h1.1, h1.2, rfl⟩).trans (hu a₂ ⟨h2.1, h2.2, hEq.symm⟩).symm)
        (fun b _ ↦ by obtain ⟨a, ha, _⟩ := hbij b
                      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha.1, ha.2.1⟩, ha.2.2⟩)
    rw [h1, Finset.sum_const, nsmul_eq_mul, hcard]
  ext b; rw [PMF.uniformFintype_apply, PMF.map_apply, tsum_fintype]
  obtain ⟨a₀, ⟨ha₀S, ha₀p, ha₀f⟩, huniq⟩ := hbij b
  rw [Finset.sum_eq_single a₀]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha₀f.symm h), PMF.filter_apply,
      Set.indicator_of_mem ha₀S, ha₀p, hZ,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _)),
      mul_comm ((Fintype.card β : ℝ≥0∞)⁻¹), ← mul_assoc, ENNReal.mul_inv_cancel hc0 hcT, one_mul]
  · intro a _ ha; split_ifs with hfab
    · rw [PMF.filter_apply]; by_cases haS : a ∈ S
      · rcases hp a haS with hpc | hp0
        · exact absurd (huniq a ⟨haS, hpc, hfab.symm⟩) ha
        · rw [Set.indicator_of_mem haS, hp0, zero_mul]
      · rw [Set.indicator_of_notMem haS, zero_mul]
    · rfl
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Algorithm 1 (`rsilh`) outputs the exact uniform distribution on properly labeled size-`6n`
silhouette graphs. -/
theorem rsilhPMF_eq_uniform (n : ℕ) (hn : 1 ≤ n) :
    let _ : Nonempty (LabeledCRGraph ⟨6 * n, 3 * n, 0, 0, 0⟩) :=
      nonempty_labeledCRGraph_silhouette n hn
    rsilhPMF n hn = PMF.uniformFintype (LabeledCRGraph ⟨6 * n, 3 * n, 0, 0, 0⟩) := by
  classical
  have : Nonempty (LabeledCRGraph ⟨6 * n, 3 * n, 0, 0, 0⟩) :=
    nonempty_labeledCRGraph_silhouette n hn
  let c : ℝ≥0∞ := ((t2 (3 * n) * t3 (2 * n) : ℕ) : ℝ≥0∞)⁻¹
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hcT : c ≠ ⊤ := ENNReal.inv_ne_top.mpr <| Nat.cast_ne_zero.mpr <| fun h ↦ by
    rcases mul_eq_zero.mp h with h2 | h3
    · have := t2_mul_denom (3 * n); rw [h2, mul_zero] at this; exact (Nat.factorial_pos _).ne this
    · have := t3_mul_denom (2 * n); rw [h3, mul_zero] at this; exact (Nat.factorial_pos _).ne this
  refine filter_map_uniform (rawRsilhPMF n) _ _ (rawRsilhPMF_connected_witness n hn) c hc0 hcT
    (fun p _ ↦ by rw [rawRsilhPMF_apply]; split_ifs <;> simp [c]) fun Γ ↦ ?_
  let q := silhouetteEquiv n hn Γ
  refine ⟨(q.1.1.1, q.1.2.1), ⟨q.2, ?_, ?_⟩, ?_⟩
  · rw [rawRsilhPMF_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨q.1.1.2, q.1.2.2⟩ h)]
  · dsimp only; split_ifs with h'
    · exact (silhouetteEquiv n hn).symm_apply_apply Γ
    · exact absurd ⟨q.1.1.2, q.1.2.2, q.2⟩ h'
  · rintro ⟨s₂, s₃⟩ ⟨hconn, hp, hf⟩
    rw [rawRsilhPMF_apply] at hp
    have h12 : (∀ x, s₂ x ≠ x ∧ s₂ (s₂ x) = x) ∧ (∀ x, s₃ x ≠ x ∧ s₃ (s₃ (s₃ x)) = x) := by
      by_contra h; rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)] at hp; exact hc0 hp.symm
    dsimp only at hf; split_ifs at hf with h'
    · have h1 := congr_arg (silhouetteEquiv n hn) hf; rw [Equiv.apply_symm_apply] at h1
      exact Prod.ext (congr_arg (fun p ↦ p.1.1.1) h1) (congr_arg (fun p ↦ p.1.2.1) h1)
    · exact absurd ⟨h12.1, h12.2, hconn⟩ h'

end
end Papers.arxiv_2310_18923
