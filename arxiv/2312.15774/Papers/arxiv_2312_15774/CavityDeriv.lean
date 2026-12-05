module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v1),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15774.CavityFirstDeriv

import Mathlib.Tactic
import all Papers.arxiv_2312_15774.CavityFirstDeriv

/-!
# Signed Replica Cavity Rewriting, Exponential Comparison, and Remainder Bounds

This module proves the multiset-signed $2n$ / $4n$ replica rewriting of `nuTDerivGen` and
`nuTZeroDeriv`, the exponential comparison inequality `lem_exp_decay_gen`, and the first- and
second-order Taylor remainder bounds on $[0, 1]$.

## Main declarations

- **Signed $2n$ / $4n$ replica rewriting**: `replicaSign`, `nuTDerivGen_eq_sum_replicaSign`,
  `derivative_two_gen`, `nuTZeroDeriv_eq_sum_replicaSign`.
- **Exponential comparison inequality**: `lem_exp_decay_gen`.
- **First- and second-order interpolation remainder bounds**: `abs_nu_sub_nuT_zero_le`,
  `abs_nuT_zero_sub_nu_le`, `nuTDeriv2Gen`, `continuous_nuTDeriv2Gen`, `hasDerivAt_nuTDerivGen`,
  `abs_nu_sub_nuT_zero_sub_deriv_le`, `abs_nuT_zero_add_deriv_sub_nu_le`.

## Source correspondence

- `main.tex` (`arXiv:2312.15774v1`):
  - Section 3 (`\label{derivative-2}` & `\label{eq:Rnf}`, lines 579–590;
    `\label{eq:1st approx}` & `\label{eq:2nd approx}`, lines 593–599, 627–629;
    `\label{lem:exp decay}`, lines 601–604) and Appendix A (lines 2283–2286, 2305–2307,
    2501–2514).
-/

public section

open Finset Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2312_15774

open ProbabilityTheory

/-! ### 2. Signed $2n$ / $4n$ Replica Rewriting -/

/-- Multiset replica-pair sign $(-1)^{|\{\!\{a, b\}\!\} \cap [n]|}$: equal to $+1$ when both
`a, b < n` or both `a, b ≥ n`, and $-1$ when one lies in $[n]$ and the other lies in $[2n] \setminus
[n]$. -/
def replicaSign (n : ℕ) {m : ℕ} (a b : Fin m) : ℝ := if (a.1 < n ↔ b.1 < n) then 1 else -1

theorem replicaSign_def (n : ℕ) {m : ℕ} (a b : Fin m) :
    replicaSign n a b = if (a.1 < n ↔ b.1 < n) then 1 else -1 := by rfl

@[simp, grind =]
theorem replicaSign_castAdd_castAdd (n : ℕ) (k l : Fin n) :
    replicaSign n (Fin.castAdd n k) (Fin.castAdd n l) = 1 := by simp [replicaSign, k.isLt, l.isLt]

@[simp, grind =]
theorem replicaSign_castAdd_addNat (n : ℕ) (k l : Fin n) :
    replicaSign n (Fin.castAdd n k) (l.addNat n) = -1 := by simp [replicaSign, k.isLt]

@[simp, grind =]
theorem replicaSign_addNat_castAdd (n : ℕ) (k l : Fin n) :
    replicaSign n (k.addNat n) (Fin.castAdd n l) = -1 := by simp [replicaSign, l.isLt]

@[simp, grind =]
theorem replicaSign_addNat_addNat (n : ℕ) (k l : Fin n) :
    replicaSign n (k.addNat n) (l.addNat n) = 1 := by simp [replicaSign]
private lemma sum_fin_double_sq {α : Type*} [AddCommMonoid α] (n : ℕ)
    (g : Fin (2 * n) → Fin (2 * n) → α) : (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), g a b) =
      (∑ k : Fin n, ∑ l : Fin n, g (Fin.cast (by omega : n + n = 2 * n) (Fin.castAdd n k))
          (Fin.cast (by omega : n + n = 2 * n) (Fin.castAdd n l))) +
        (∑ k : Fin n, ∑ l : Fin n, g (Fin.cast (by omega : n + n = 2 * n) (Fin.castAdd n k))
          (Fin.cast (by omega : n + n = 2 * n) (Fin.natAdd n l))) +
        (∑ k : Fin n, ∑ l : Fin n, g (Fin.cast (by omega : n + n = 2 * n) (Fin.natAdd n k))
          (Fin.cast (by omega : n + n = 2 * n) (Fin.castAdd n l))) +
        (∑ k : Fin n, ∑ l : Fin n, g (Fin.cast (by omega : n + n = 2 * n) (Fin.natAdd n k))
          (Fin.cast (by omega : n + n = 2 * n) (Fin.natAdd n l))) := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) := finSumFinEquiv.trans (finCongr (by omega))
  have hl : ∀ k : Fin n, e (.inl k) = Fin.cast (by omega : n + n = 2 * n) (Fin.castAdd n k) :=
    fun k ↦ by ext; simp [e]
  have hr : ∀ k : Fin n, e (.inr k) = Fin.cast (by omega : n + n = 2 * n) (Fin.natAdd n k) :=
    fun k ↦ by ext; simp [e]
  have hin : ∀ a : Fin (2 * n), (∑ b : Fin (2 * n), g a b) =
      (∑ l : Fin n, g a (Fin.cast (by omega : n + n = 2 * n) (Fin.castAdd n l))) +
        (∑ l : Fin n, g a (Fin.cast (by omega : n + n = 2 * n) (Fin.natAdd n l))) := fun a ↦ by
    rw [← Equiv.sum_comp e (fun b ↦ g a b), Fintype.sum_sum_type]; simp_rw [hl, hr]
  rw [← Equiv.sum_comp e]; simp_rw [hin, Fintype.sum_sum_type, hl, hr, Finset.sum_add_distrib]; abel
private lemma nuT_four_fresh_pair {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (f : (Fin n → Config N S) → ℝ) {r₁ r₂ : Fin (4 * n)} (hr₁ : n ≤ r₁.1) (hr₂ : n ≤ r₂.1) :
    nuT hN β D h p q t (fun σ : Fin (4 * n) → Config N S ↦
        lastSpinProd hN r₁ r₂ σ * (overlapMinus hN r₁ r₂ σ - targetOverlapGen p q r₁ r₂) *
          f (σ ∘ Fin.castLEEmb (by omega : n ≤ 4 * n))) = if r₁ = r₂ then
        nuT hN β D h p q t (fun σ : Fin (n + 2) → Config N S ↦
          lastSpinProd hN (Fin.natAdd n 0) (Fin.natAdd n 0) σ *
            (overlapMinus hN (Fin.natAdd n 0) (Fin.natAdd n 0) σ - p) * f (σ ∘ Fin.castAdd 2)) else
        nuT hN β D h p q t (fun σ : Fin (n + 2) → Config N S ↦
          lastSpinProd hN (Fin.natAdd n 0) (Fin.natAdd n 1) σ *
            (overlapMinus hN (Fin.natAdd n 0) (Fin.natAdd n 1) σ - q) * f (σ ∘ Fin.castAdd 2)) := by
  have hn1 : 1 ≤ n := by have := r₁.isLt; omega
  let alt : Fin (4 * n) := if r₁.1 = n then ⟨n + 1, by omega⟩ else ⟨n, by omega⟩
  have halt_ge : n ≤ alt.1 := by by_cases h1 : r₁.1 = n <;> simp [alt, h1]
  have halt_ne : alt ≠ r₁ := fun heq ↦ by
    have hv := congrArg Fin.val heq; by_cases h1 : r₁.1 = n <;> simp [alt, h1] at hv
    exact h1 hv.symm
  let r₂' : Fin (4 * n) := if r₁ = r₂ then alt else r₂
  have hr₂'_ge : n ≤ r₂'.1 := by dsimp [r₂']; split_ifs <;> assumption
  have hr₂'_ne : r₁ ≠ r₂' := by
    dsimp [r₂']; split_ifs with h12
    · exact halt_ne.symm
    · exact h12
  let eFun : Fin (n + 2) → Fin (4 * n) := fun i ↦
    if hi : i.1 < n then ⟨i.1, by omega⟩ else if i.1 = n then r₁ else r₂'
  have he_lt : ∀ {i : Fin (n + 2)} (hi : i.1 < n), (eFun i).1 = i.1 := fun hi ↦ by simp [eFun, hi]
  have he_ge : ∀ {i : Fin (n + 2)}, ¬i.1 < n → n ≤ (eFun i).1 := fun {i} hi ↦ by
    dsimp [eFun]; simp only [hi, ↓reduceDIte]; split_ifs <;> assumption
  have he_n : eFun (Fin.natAdd n 0) = r₁ := Fin.ext (by change (eFun ⟨n + 0, _⟩).1 = _; simp [eFun])
  have he_n1 : eFun (Fin.natAdd n 1) = r₂' :=
    Fin.ext (by change (eFun ⟨n + 1, _⟩).1 = _; simp [eFun])
  let e : Fin (n + 2) ↪ Fin (4 * n) := ⟨eFun, fun i j hij ↦ by
    have hv : (eFun i).1 = (eFun j).1 := congrArg Fin.val hij
    by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
    · rw [he_lt hi, he_lt hj] at hv; exact Fin.ext hv
    · have := he_ge hj; rw [he_lt hi] at hv; omega
    · have := he_ge hi; rw [he_lt hj] at hv; omega
    · rcases (by omega : i.1 = n ∨ i.1 = n + 1) with hi' | hi' <;>
        rcases (by omega : j.1 = n ∨ j.1 = n + 1) with hj' | hj'
      · exact Fin.ext (hi'.trans hj'.symm)
      · have hri : eFun i = r₁ := (congrArg eFun (Fin.ext (by simp [hi']))).trans he_n
        have hrj : eFun j = r₂' := (congrArg eFun (Fin.ext (by simp [hj']))).trans he_n1
        exact absurd (hri.symm.trans (hij.trans hrj)) hr₂'_ne
      · have hri : eFun i = r₂' := (congrArg eFun (Fin.ext (by simp [hi']))).trans he_n1
        have hrj : eFun j = r₁ := (congrArg eFun (Fin.ext (by simp [hj']))).trans he_n
        exact absurd (hrj.symm.trans (hij.symm.trans hri)) hr₂'_ne
      · exact Fin.ext (hi'.trans hj'.symm)⟩
  have hec : ∀ σ : Fin (4 * n) → Config N S,
      (σ ∘ e) ∘ Fin.castAdd 2 = σ ∘ Fin.castLEEmb (by omega : n ≤ 4 * n) := fun σ ↦ by
    funext i; change σ (eFun (Fin.castAdd 2 i)) = σ (Fin.castLEEmb _ i)
    exact congrArg σ (Fin.ext (by simp [eFun, i.isLt]))
  by_cases h12 : r₁ = r₂
  · subst h12; simp only [↓reduceIte, targetOverlapGen_self, ← nuT_reindex hN β D h p q t e]
    exact congrArg (nuT hN β D h p q t) (funext fun σ ↦ by
      rw [lastSpinProd_comp, overlapMinus_comp, show e (Fin.natAdd n 0) = r₁ from he_n, hec])
  · simp only [h12, ↓reduceIte, targetOverlapGen_of_ne p q h12, ← nuT_reindex hN β D h p q t e]
    exact congrArg (nuT hN β D h p q t) (funext fun σ ↦ by
      rw [lastSpinProd_comp, overlapMinus_comp, show e (Fin.natAdd n 0) = r₁ from he_n,
        show e (Fin.natAdd n 1) = r₂' from he_n1, show r₂' = r₂ by simp [r₂', h12], hec])
private lemma sum_dq_ite (Dval Qval : ℝ) (m : ℕ) :
    (∑ k : Fin m, ∑ l : Fin m, if k = l then Dval else Qval) =
      (m : ℝ) * Dval + ((m : ℝ) * ((m : ℝ) - 1)) * Qval := by
  have hinner : ∀ k : Fin m, (∑ l : Fin m, if k = l then Dval else Qval) =
      Dval + ((m : ℝ) - 1) * Qval := fun k ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]; simp only [↓reduceIte]
    have hc : (∑ l ∈ Finset.univ.erase k, if k = l then Dval else Qval) =
        ∑ _l ∈ Finset.univ.erase k, Qval := Finset.sum_congr rfl fun l hl ↦ by
      simp [Ne.symm (Finset.ne_of_mem_erase hl)]
    rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases m with _ | m
    · exact k.elim0
    · simp [Nat.cast_add]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Exact signed $4n$-replica algebraic identity for `nuTDerivGen hN β D h p q t f` valid for
every $t \in \mathbb{R}$ (including $t = 0$). -/
theorem nuTDerivGen_eq_sum_replicaSign {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (f : (Fin n → Config N S) → ℝ) : nuTDerivGen hN β D h p q t f =
      (β ^ 2 / 2) * ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), replicaSign n a b *
        (nuT hN β D h p q t (fun σ : Fin (4 * n) → Config N S ↦
            lastSpinProd hN (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) a))
                (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) b)) σ *
              (overlapMinus hN (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) a))
                  (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) b)) σ -
                targetOverlapGen p q
                  (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) a))
                  (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) b))) *
              f (σ ∘ Fin.castLEEmb (by omega : n ≤ 4 * n))) -
          nuT hN β D h p q t (fun σ : Fin (4 * n) → Config N S ↦
            lastSpinProd hN (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) a))
                (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) b)) σ *
              (overlapMinus hN (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) a))
                  (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) b)) σ -
                targetOverlapGen p q
                  (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) a))
                  (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) b))) *
              f (σ ∘ Fin.castLEEmb (by omega : n ≤ 4 * n)))) := by
  let e4 : Fin n ↪ Fin (4 * n) := Fin.castLEEmb (by omega : n ≤ 4 * n)
  let ι1 : Fin (2 * n) → Fin (4 * n) :=
    fun a ↦ Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) a)
  let ι2 : Fin (2 * n) → Fin (4 * n) :=
    fun a ↦ Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) a)
  let T4 : Fin (4 * n) → Fin (4 * n) → ℝ := fun r₁ r₂ ↦ nuT hN β D h p q t (fun σ ↦
    lastSpinProd hN r₁ r₂ σ * (overlapMinus hN r₁ r₂ σ - targetOverlapGen p q r₁ r₂) * f (σ ∘ e4))
  let Dval : ℝ := nuT hN β D h p q t (fun σ : Fin (n + 2) → Config N S ↦
    lastSpinProd hN (Fin.natAdd n 0) (Fin.natAdd n 0) σ *
      (overlapMinus hN (Fin.natAdd n 0) (Fin.natAdd n 0) σ - p) * f (σ ∘ Fin.castAdd 2))
  let Qval : ℝ := nuT hN β D h p q t (fun σ : Fin (n + 2) → Config N S ↦
    lastSpinProd hN (Fin.natAdd n 0) (Fin.natAdd n 1) σ *
      (overlapMinus hN (Fin.natAdd n 0) (Fin.natAdd n 1) σ - q) * f (σ ∘ Fin.castAdd 2))
  let j0 : Fin n → Fin (2 * n) := fun k ↦ Fin.cast (by omega : n + n = 2 * n) (Fin.castAdd n k)
  let j1 : Fin n → Fin (2 * n) := fun k ↦ Fin.cast (by omega : n + n = 2 * n) (Fin.natAdd n k)
  have hcc : ∀ k l : Fin n, T4 (ι1 (j0 k)) (ι1 (j0 l)) =
      nuT hN β D h p q t (fun σ : Fin n → Config N S ↦
        lastSpinProd hN k l σ * (overlapMinus hN k l σ - targetOverlapGen p q k l) * f σ) := by
    intro k l; dsimp only [T4]; rw [← nuT_reindex hN β D h p q t e4]
    refine congrArg (nuT hN β D h p q t) (funext fun σ ↦ ?_)
    have hk : e4 k = ι1 (j0 k) := by ext; simp [e4, ι1, j0]
    have hl : e4 l = ι1 (j0 l) := by ext; simp [e4, ι1, j0]
    have hQ : targetOverlapGen p q (e4 k) (e4 l) = targetOverlapGen p q k l := by
      by_cases hkl : k = l; · subst hkl; simp
      · rw [targetOverlapGen_of_ne p q hkl, targetOverlapGen_of_ne p q (e4.injective.ne hkl)]
    rw [lastSpinProd_comp, overlapMinus_comp, ← hk, ← hl, hQ]
  have hcn : ∀ k l : Fin n, T4 (ι1 (j0 k)) (ι1 (j1 l)) =
      nuT hN β D h p q t (fun σ : Fin (n + n) → Config N S ↦
        lastSpinProd hN (Fin.castAdd n k) (Fin.natAdd n l) σ *
          (overlapMinus hN (Fin.castAdd n k) (Fin.natAdd n l) σ - q) * f (σ ∘ Fin.castAdd n)) := by
    intro k l; dsimp only [T4]; let emb : Fin (n + n) ↪ Fin (4 * n) := Fin.castLEEmb (by omega)
    have h1 : emb (Fin.castAdd n k) = ι1 (j0 k) := by ext; simp [emb, ι1, j0]
    have h2 : emb (Fin.natAdd n l) = ι1 (j1 l) := by ext; simp [emb, ι1, j1]
    have hne : emb (Fin.castAdd n k) ≠ emb (Fin.natAdd n l) := by
      intro h; have := congrArg Fin.val h; simp [emb] at this; omega
    rw [← nuT_reindex hN β D h p q t emb, ← h1, ← h2, targetOverlapGen_of_ne p q hne]
    exact congrArg (nuT hN β D h p q t) (funext fun σ ↦ by
      rw [lastSpinProd_comp, overlapMinus_comp, show (σ ∘ emb) ∘ Fin.castAdd n = σ ∘ e4 from
        funext fun i ↦ congrArg σ (Fin.ext (by simp [emb, e4]))])
  have hnc : ∀ k l : Fin n, T4 (ι1 (j1 k)) (ι1 (j0 l)) =
      nuT hN β D h p q t (fun σ : Fin (n + n) → Config N S ↦
        lastSpinProd hN (Fin.castAdd n l) (Fin.natAdd n k) σ *
          (overlapMinus hN (Fin.castAdd n l) (Fin.natAdd n k) σ - q) * f (σ ∘ Fin.castAdd n)) :=
    fun k l ↦ (congrArg (nuT hN β D h p q t) (funext fun σ ↦ by
      rw [lastSpinProd_comm, overlapMinus_comm, targetOverlapGen_comm])).trans (hcn l k)
  have hnn : ∀ k l : Fin n, T4 (ι1 (j1 k)) (ι1 (j1 l)) = if k = l then Dval else Qval :=
    fun k l ↦ by
      dsimp only [T4]
      rw [nuT_four_fresh_pair hN β D h p q t f (by simp [ι1, j1]) (by simp [ι1, j1])]
      have heq : ι1 (j1 k) = ι1 (j1 l) ↔ k = l := ⟨fun h ↦ Fin.ext (by
        have := congrArg Fin.val h
        simp only [ι1, j1, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at this; omega),
        fun h ↦ by subst h; rfl⟩
      simp_rw [heq]; rfl
  have hs00 : ∀ k l : Fin n, replicaSign n (j0 k) (j0 l) = 1 :=
    fun k l ↦ by simp [replicaSign, j0, k.isLt, l.isLt]
  have hs01 : ∀ k l : Fin n, replicaSign n (j0 k) (j1 l) = -1 :=
    fun k l ↦ by simp [replicaSign, j0, j1, k.isLt]
  have hs10 : ∀ k l : Fin n, replicaSign n (j1 k) (j0 l) = -1 :=
    fun k l ↦ by simp [replicaSign, j0, j1, l.isLt]
  have hs11 : ∀ k l : Fin n, replicaSign n (j1 k) (j1 l) = 1 := fun k l ↦ by simp [replicaSign, j1]
  have hS1 : (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), replicaSign n a b * T4 (ι1 a) (ι1 b)) =
      (∑ k : Fin n, ∑ l : Fin n, nuT hN β D h p q t (fun σ : Fin n → Config N S ↦
          lastSpinProd hN k l σ * (overlapMinus hN k l σ - targetOverlapGen p q k l) * f σ)) -
        2 * (∑ k : Fin n, ∑ l : Fin n, nuT hN β D h p q t (fun σ : Fin (n + n) → Config N S ↦
          lastSpinProd hN (Fin.castAdd n k) (Fin.natAdd n l) σ *
            (overlapMinus hN (Fin.castAdd n k) (Fin.natAdd n l) σ - q) * f (σ ∘ Fin.castAdd n))) +
        ((n : ℝ) * Dval + (n : ℝ) * ((n : ℝ) - 1) * Qval) := by
    rw [sum_fin_double_sq]
    change (∑ k : Fin n, ∑ l : Fin n, replicaSign n (j0 k) (j0 l) * T4 (ι1 (j0 k)) (ι1 (j0 l))) +
        (∑ k : Fin n, ∑ l : Fin n, replicaSign n (j0 k) (j1 l) * T4 (ι1 (j0 k)) (ι1 (j1 l))) +
        (∑ k : Fin n, ∑ l : Fin n, replicaSign n (j1 k) (j0 l) * T4 (ι1 (j1 k)) (ι1 (j0 l))) +
        (∑ k : Fin n, ∑ l : Fin n, replicaSign n (j1 k) (j1 l) * T4 (ι1 (j1 k)) (ι1 (j1 l))) = _
    simp_rw [hs00, hs01, hs10, hs11, one_mul, neg_one_mul, hcc, hcn, hnc, hnn]
    have hsymm : (∑ k : Fin n, ∑ l : Fin n, -nuT hN β D h p q t (fun σ : Fin (n + n) → Config N S ↦
          lastSpinProd hN (Fin.castAdd n l) (Fin.natAdd n k) σ *
            (overlapMinus hN (Fin.castAdd n l) (Fin.natAdd n k) σ - q) * f (σ ∘ Fin.castAdd n))) =
        ∑ k : Fin n, ∑ l : Fin n, -nuT hN β D h p q t (fun σ : Fin (n + n) → Config N S ↦
          lastSpinProd hN (Fin.castAdd n k) (Fin.natAdd n l) σ *
            (overlapMinus hN (Fin.castAdd n k) (Fin.natAdd n l) σ - q) *
            f (σ ∘ Fin.castAdd n)) := Finset.sum_comm
    rw [hsymm, sum_dq_ite Dval Qval n]; simp only [Finset.sum_neg_distrib]; ring
  have hS2 : (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), replicaSign n a b * T4 (ι2 a) (ι2 b)) =
      2 * (n : ℝ) * Dval - 2 * (n : ℝ) * Qval := by
    have ht2 : ∀ a b : Fin (2 * n), T4 (ι2 a) (ι2 b) = if a = b then Dval else Qval := fun a b ↦ by
      dsimp only [T4]
      rw [nuT_four_fresh_pair hN β D h p q t f (by simp [ι2]; omega) (by simp [ι2]; omega)]
      have heq : ι2 a = ι2 b ↔ a = b := ⟨fun h ↦ Fin.ext (by
        have := congrArg Fin.val h; simp only [ι2, Fin.val_cast, Fin.val_natAdd] at this; omega),
        fun h ↦ by subst h; rfl⟩
      simp_rw [heq]; rfl
    simp_rw [ht2]; rw [sum_fin_double_sq]
    change (∑ k : Fin n, ∑ l : Fin n,
          replicaSign n (j0 k) (j0 l) * if j0 k = j0 l then Dval else Qval) +
        (∑ k : Fin n, ∑ l : Fin n,
          replicaSign n (j0 k) (j1 l) * if j0 k = j1 l then Dval else Qval) +
        (∑ k : Fin n, ∑ l : Fin n,
          replicaSign n (j1 k) (j0 l) * if j1 k = j0 l then Dval else Qval) +
        (∑ k : Fin n, ∑ l : Fin n,
          replicaSign n (j1 k) (j1 l) * if j1 k = j1 l then Dval else Qval) = _
    simp_rw [hs00, hs01, hs10, hs11, one_mul, neg_one_mul, Finset.sum_neg_distrib]
    have hj0_inj : ∀ k l : Fin n, j0 k = j0 l ↔ k = l := fun k l ↦ ⟨fun h ↦ Fin.ext (by
      have := congrArg Fin.val h; simp only [j0, Fin.val_cast, Fin.val_castAdd] at this
      exact this), fun h ↦ by subst h; rfl⟩
    have hj1_inj : ∀ k l : Fin n, j1 k = j1 l ↔ k = l := fun k l ↦ ⟨fun h ↦ Fin.ext (by
      have := congrArg Fin.val h; simp only [j1, Fin.val_cast, Fin.val_natAdd] at this; omega),
      fun h ↦ by subst h; rfl⟩
    have h01 : ∀ k l : Fin n, (if j0 k = j1 l then Dval else Qval) = Qval := fun k l ↦ by
      simp [j0, j1, Fin.ext_iff]; omega
    have h10 : ∀ k l : Fin n, (if j1 k = j0 l then Dval else Qval) = Qval := fun k l ↦ by
      simp [j0, j1, Fin.ext_iff]; omega
    simp_rw [hj0_inj, hj1_inj, h01, h10, sum_dq_ite Dval Qval n, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  change nuTDerivGen hN β D h p q t f = (β ^ 2 / 2) *
    ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), replicaSign n a b * (T4 (ι1 a) (ι1 b) - T4 (ι2 a) (ι2 b))
  simp_rw [mul_sub, Finset.sum_sub_distrib, hS1, hS2]
  rw [nuTDerivGen_def]; dsimp only [Dval, Qval]; ring

/-- Signed $4n$-replica derivative identity for $\frac{d}{dt}\nu_t(f)$ on $t \in (0, 1)$
(`\label{derivative-2}` with the corrected $-\mathcal{R}_{n, f}$ sign). -/
theorem derivative_two_gen {N S n : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ) (hq : 0 ≤ q)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (f : (Fin n → Config N S) → ℝ) :
    deriv (fun s ↦ nuT hN β D h p q s f) t =
      (β ^ 2 / 2) * ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), replicaSign n a b *
        (nuT hN β D h p q t (fun σ : Fin (4 * n) → Config N S ↦
            lastSpinProd hN (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) a))
                (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) b)) σ *
              (overlapMinus hN (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) a))
                  (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) b)) σ -
                targetOverlapGen p q
                  (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) a))
                  (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) b))) *
              f (σ ∘ Fin.castLEEmb (by omega : n ≤ 4 * n))) -
          nuT hN β D h p q t (fun σ : Fin (4 * n) → Config N S ↦
            lastSpinProd hN (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) a))
                (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) b)) σ *
              (overlapMinus hN (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) a))
                  (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) b)) σ -
                targetOverlapGen p q
                  (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) a))
                  (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) b))) *
              f (σ ∘ Fin.castLEEmb (by omega : n ≤ 4 * n)))) := by
  rw [deriv_nuT_gen hN β D h p q hq ht f, nuTDerivGen_eq_sum_replicaSign]

/-- Signed $4n$-replica identity for the decoupled derivative `nuTZeroDeriv` at $t = 0$. -/
theorem nuTZeroDeriv_eq_sum_replicaSign {N S n : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ)
    (f : (Fin n → Config N S) → ℝ) : nuTZeroDeriv hN β D h p q f =
      (β ^ 2 / 2) * ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), replicaSign n a b *
        (nuT hN β D h p q 0 (fun σ : Fin (4 * n) → Config N S ↦
            lastSpinProd hN (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) a))
                (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) b)) σ *
              (overlapMinus hN (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) a))
                  (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) b)) σ -
                targetOverlapGen p q
                  (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) a))
                  (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.castAdd (2 * n) b))) *
              f (σ ∘ Fin.castLEEmb (by omega : n ≤ 4 * n))) -
          nuT hN β D h p q 0 (fun σ : Fin (4 * n) → Config N S ↦
            lastSpinProd hN (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) a))
                (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) b)) σ *
              (overlapMinus hN (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) a))
                  (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) b)) σ -
                targetOverlapGen p q
                  (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) a))
                  (Fin.cast (by omega : 2 * n + 2 * n = 4 * n) (Fin.natAdd (2 * n) b))) *
              f (σ ∘ Fin.castLEEmb (by omega : n ≤ 4 * n)))) :=
  nuTDerivGen_eq_sum_replicaSign hN β D h p q 0 f

/-! ### 3. Exponential Comparison Inequality -/
private lemma abs_lastSpinProd_mul_overlapMinus_sub_le {N S m : ℕ} (hN : 1 ≤ N)
    {p q : ℝ} (hp0 : 0 ≤ p) (hpS : p ≤ (S : ℝ) ^ 2) (hq0 : 0 ≤ q) (hqS : q ≤ (S : ℝ) ^ 2)
    (k l : Fin m) (σ : Fin m → Config N S) :
    |lastSpinProd hN k l σ * (overlapMinus hN k l σ - targetOverlapGen p q k l)| ≤
      2 * (S : ℝ) ^ 4 := by
  have hQ : |targetOverlapGen p q k l| ≤ (S : ℝ) ^ 2 := by
    by_cases hkl : k = l
    · subst hkl; rw [targetOverlapGen_self, abs_of_nonneg hp0]; exact hpS
    · rw [targetOverlapGen_of_ne p q hkl, abs_of_nonneg hq0]; exact hqS
  rw [abs_mul]; exact ((mul_le_mul (abs_lastSpinProd_le hN k l σ) (abs_sub _ _) (abs_nonneg _)
    (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left
      (add_le_add (abs_overlapMinus_le hN k l σ) hQ) (sq_nonneg _))).trans_eq (by ring)
private lemma neg_bound_nuTDerivGen_of_nonneg {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (hp0 : 0 ≤ p) (hpS : p ≤ (S : ℝ) ^ 2) (hq0 : 0 ≤ q) (hqS : q ≤ (S : ℝ) ^ 2)
    {f : (Fin n → Config N S) → ℝ} (hf : ∀ σ, 0 ≤ f σ) :
    -(6 * (n : ℝ) ^ 2 * β ^ 2 * (S : ℝ) ^ 4) * nuT hN β D h p q t f ≤
      nuTDerivGen hN β D h p q t f := by
  rcases eq_or_ne n 0 with rfl | hn; · simp [nuTDerivGen_def]
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
  have hterm : ∀ {m : ℕ} (a b : Fin m) (e : Fin n ↪ Fin m),
      -(2 * (S : ℝ) ^ 4) * nuT hN β D h p q t f ≤ nuT hN β D h p q t (fun σ : Fin m → Config N S ↦
          lastSpinProd hN a b σ * (overlapMinus hN a b σ - targetOverlapGen p q a b) * f (σ ∘ e)) ∧
      nuT hN β D h p q t (fun σ : Fin m → Config N S ↦
          lastSpinProd hN a b σ * (overlapMinus hN a b σ - targetOverlapGen p q a b) * f (σ ∘ e)) ≤
        (2 * (S : ℝ) ^ 4) * nuT hN β D h p q t f := fun a b e ↦ by
    rw [← nuT_reindex hN β D h p q t e f, ← nuT_const_mul, ← nuT_const_mul]
    refine ⟨nuT_mono hN β D h p q t fun σ ↦ ?_, nuT_mono hN β D h p q t fun σ ↦ ?_⟩
    · simpa [mul_assoc] using mul_le_mul_of_nonneg_right
        (abs_le.mp (abs_lastSpinProd_mul_overlapMinus_sub_le hN hp0 hpS hq0 hqS a b σ)).1 (hf _)
    · exact mul_le_mul_of_nonneg_right
        (abs_le.mp (abs_lastSpinProd_mul_overlapMinus_sub_le hN hp0 hpS hq0 hqS a b σ)).2 (hf _)
  have h1 : -((n : ℝ) ^ 2 * (2 * (S : ℝ) ^ 4)) * nuT hN β D h p q t f ≤
      ∑ k : Fin n, ∑ l : Fin n, nuT hN β D h p q t (fun σ : Fin n → Config N S ↦
        lastSpinProd hN k l σ * (overlapMinus hN k l σ - targetOverlapGen p q k l) * f σ) := by
    have hs := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
      Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦
        show -(2 * (S : ℝ) ^ 4) * nuT hN β D h p q t f ≤ _ by
          simpa [Function.comp_def] using (hterm k l (Function.Embedding.refl (Fin n))).1
    simpa [Finset.sum_const, nsmul_eq_mul, mul_assoc, sq] using hs
  have h2 : ∑ k : Fin n, ∑ l : Fin n, nuT hN β D h p q t (fun σ : Fin (n + n) → Config N S ↦
        lastSpinProd hN (Fin.castAdd n k) (Fin.natAdd n l) σ *
          (overlapMinus hN (Fin.castAdd n k) (Fin.natAdd n l) σ - q) * f (σ ∘ Fin.castAdd n)) ≤
      ((n : ℝ) ^ 2 * (2 * (S : ℝ) ^ 4)) * nuT hN β D h p q t f := by
    have hs : _ ≤ ∑ _k : Fin n, ∑ _l : Fin n, ((2 * (S : ℝ) ^ 4) * nuT hN β D h p q t f) :=
      Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ by
        have hne : Fin.castAdd n k ≠ Fin.natAdd n l := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        have hb := (hterm (Fin.castAdd n k) (Fin.natAdd n l) (Fin.castAddEmb n)).2
        simp_rw [targetOverlapGen_of_ne p q hne, Fin.coe_castAddEmb] at hb; exact hb
    simpa [Finset.sum_const, nsmul_eq_mul, mul_assoc, sq] using hs
  have h3 : -(2 * (S : ℝ) ^ 4) * nuT hN β D h p q t f ≤
      nuT hN β D h p q t (fun σ : Fin (n + 2) → Config N S ↦
        lastSpinProd hN (Fin.natAdd n 0) (Fin.natAdd n 1) σ *
          (overlapMinus hN (Fin.natAdd n 0) (Fin.natAdd n 1) σ - q) * f (σ ∘ Fin.castAdd 2)) := by
    have hne : Fin.natAdd n (0 : Fin 2) ≠ Fin.natAdd n 1 := by
      intro h; have := congrArg Fin.val h; simp at this
    have hb := (hterm (Fin.natAdd n 0) (Fin.natAdd n 1) (Fin.castAddEmb 2)).1
    simp_rw [targetOverlapGen_of_ne p q hne, Fin.coe_castAddEmb] at hb; exact hb
  have h4 : nuT hN β D h p q t (fun σ : Fin (n + 2) → Config N S ↦
        lastSpinProd hN (Fin.natAdd n 0) (Fin.natAdd n 0) σ *
          (overlapMinus hN (Fin.natAdd n 0) (Fin.natAdd n 0) σ - p) * f (σ ∘ Fin.castAdd 2)) ≤
      (2 * (S : ℝ) ^ 4) * nuT hN β D h p q t f := by
    have hb := (hterm (Fin.natAdd n 0) (Fin.natAdd n 0) (Fin.castAddEmb 2)).2
    simp_rw [targetOverlapGen_self, Fin.coe_castAddEmb] at hb; exact hb
  have hcomb : -((β ^ 2 / 2) * ((n : ℝ) ^ 2 * (2 * (S : ℝ) ^ 4)) +
          β ^ 2 * ((n : ℝ) ^ 2 * (2 * (S : ℝ) ^ 4)) +
          (β ^ 2 / 2) * (n : ℝ) * ((n : ℝ) + 1) * (2 * (S : ℝ) ^ 4) +
          (β ^ 2 / 2) * (n : ℝ) * (2 * (S : ℝ) ^ 4)) * nuT hN β D h p q t f ≤
        nuTDerivGen hN β D h p q t f := by
    rw [nuTDerivGen_def]
    have ha := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ β ^ 2 / 2)
    have hb := mul_le_mul_of_nonneg_left h2 (sq_nonneg β)
    have hc := mul_le_mul_of_nonneg_left h3
      (by positivity : 0 ≤ (β ^ 2 / 2) * (n : ℝ) * ((n : ℝ) + 1))
    have hd := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (β ^ 2 / 2) * (n : ℝ))
    linarith
  have hcoef : (β ^ 2 / 2) * ((n : ℝ) ^ 2 * (2 * (S : ℝ) ^ 4)) +
      β ^ 2 * ((n : ℝ) ^ 2 * (2 * (S : ℝ) ^ 4)) +
      (β ^ 2 / 2) * (n : ℝ) * ((n : ℝ) + 1) * (2 * (S : ℝ) ^ 4) +
      (β ^ 2 / 2) * (n : ℝ) * (2 * (S : ℝ) ^ 4) ≤ 6 * (n : ℝ) ^ 2 * β ^ 2 * (S : ℝ) ^ 4 := by
    have hpoly : 4 * (n : ℝ) ^ 2 + 2 * (n : ℝ) ≤ 6 * (n : ℝ) ^ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right hpoly (by positivity : 0 ≤ β ^ 2 * (S : ℝ) ^ 4)).trans_eq'
      (by ring) |>.trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right (neg_le_neg hcoef) (nuT_nonneg hN β D h p q t hf)).trans hcomb

/-- Exponential comparison inequality bounding $\nu_t(f)$ in terms of $\nu(f) = \nu_1(f)$
for any nonnegative $n$-replica observable $f$ when $1 \le N$, $0 \le p, q \le \mathcal{S}^2$,
and $0 \le t \le 1$. -/
theorem lem_exp_decay_gen {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (hp0 : 0 ≤ p) (hpS : p ≤ (S : ℝ) ^ 2) (hq0 : 0 ≤ q) (hqS : q ≤ (S : ℝ) ^ 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {f : (Fin n → Config N S) → ℝ} (hf : ∀ σ, 0 ≤ f σ) :
    nuT hN β D h p q t f ≤ Real.exp (6 * (n : ℝ) ^ 2 * β ^ 2 * (S : ℝ) ^ 4) * nu β D h f := by
  let c : ℝ := 6 * (n : ℝ) ^ 2 * β ^ 2 * (S : ℝ) ^ 4
  have hc0 : 0 ≤ c := by positivity
  let φ : ℝ → ℝ := fun s ↦ Real.exp (c * s) * nuT hN β D h p q s f
  have hcont : ContinuousOn φ (Icc 0 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_nuT hN β D h p q f)
  have hmono : MonotoneOn φ (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hcont (f' := fun s ↦
      Real.exp (c * s) * (c * nuT hN β D h p q s f + nuTDerivGen hN β D h p q s f)) ?_ ?_
    · intro s hs; rw [interior_Icc] at hs
      have hexp : HasDerivAt (fun x ↦ Real.exp (c * x)) (c * Real.exp (c * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul c).exp
      exact ((hexp.mul (hasDerivAt_nuT_gen hN β D h p q hq0 hs f)).hasDerivWithinAt).congr_deriv
        (by ring)
    · intro s _
      exact mul_nonneg (Real.exp_pos _).le (by
        have hneg := neg_bound_nuTDerivGen_of_nonneg hN β D h p q s hp0 hpS hq0 hqS hf
        dsimp [c]; linarith)
  have hle := hmono ⟨ht0, ht1⟩ ⟨zero_le_one, le_rfl⟩ ht1
  dsimp only [φ] at hle; rw [mul_one, nuT_one_eq_nu] at hle
  exact ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right
    (Real.one_le_exp (mul_nonneg hc0 ht0)) (nuT_nonneg hN β D h p q t hf))).trans hle

/-! ### 4. First- and Second-Order Interpolation Remainder Bounds -/

/-- First-order cavity interpolation error bound $|\nu(f) - \nu_0(f)| \le M$ whenever
$|\nu'_t(f)| \le M$ uniformly on $t \in (0, 1)$. -/
theorem abs_nu_sub_nuT_zero_le {N S n : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ) (hq : 0 ≤ q)
    {f : (Fin n → Config N S) → ℝ} {M : ℝ}
    (hM : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |nuTDerivGen hN β D h p q t f| ≤ M) :
    |nu β D h f - nuT hN β D h p q 0 f| ≤ M := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ nuT hN β D h p q t f)
    (nuTDerivGen hN β D h p q · f) zero_lt_one (continuousOn_nuT hN β D h p q f)
    (fun t ht ↦ hasDerivAt_nuT_gen hN β D h p q hq ht f)
  have hdiff : nu β D h f - nuT hN β D h p q 0 f = nuTDerivGen hN β D h p q c f := by
    rw [← nuT_one_eq_nu (N := N) (S := S) (n := n) hN β D h p q f, hslope]; simp
  rw [hdiff]; exact hM c hc

/-- Symmetric first-order cavity interpolation error bound $|\nu_0(f) - \nu(f)| \le M$. -/
theorem abs_nuT_zero_sub_nu_le {N S n : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ) (hq : 0 ≤ q)
    {f : (Fin n → Config N S) → ℝ} {M : ℝ}
    (hM : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |nuTDerivGen hN β D h p q t f| ≤ M) :
    |nuT hN β D h p q 0 f - nu β D h f| ≤ M := by
  rw [abs_sub_comm]; exact abs_nu_sub_nuT_zero_le hN β D h p q hq hM

/-- Second-order cavity interpolation derivative $\nu''_t(f)$ obtained by applying `nuTDerivGen`
linearly to each summand of `nuTDerivGen`. -/
noncomputable def nuTDeriv2Gen {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (f : (Fin n → Config N S) → ℝ) : ℝ :=
  (β ^ 2 / 2) * ∑ k : Fin n, ∑ l : Fin n, nuTDerivGen hN β D h p q t (fun σ : Fin n → Config N S ↦
      lastSpinProd hN k l σ * (overlapMinus hN k l σ - targetOverlapGen p q k l) * f σ) -
    β ^ 2 * ∑ k : Fin n, ∑ l : Fin n, nuTDerivGen hN β D h p q t (fun σ : Fin (n + n) → Config N S ↦
      lastSpinProd hN (Fin.castAdd n k) (Fin.natAdd n l) σ *
        (overlapMinus hN (Fin.castAdd n k) (Fin.natAdd n l) σ - q) * f (σ ∘ Fin.castAdd n)) +
    (β ^ 2 / 2) * (n : ℝ) * ((n : ℝ) + 1) *
      nuTDerivGen hN β D h p q t (fun σ : Fin (n + 2) → Config N S ↦
        lastSpinProd hN (Fin.natAdd n 0) (Fin.natAdd n 1) σ *
          (overlapMinus hN (Fin.natAdd n 0) (Fin.natAdd n 1) σ - q) * f (σ ∘ Fin.castAdd 2)) -
    (β ^ 2 / 2) * (n : ℝ) * nuTDerivGen hN β D h p q t (fun σ : Fin (n + 2) → Config N S ↦
      lastSpinProd hN (Fin.natAdd n 0) (Fin.natAdd n 0) σ *
        (overlapMinus hN (Fin.natAdd n 0) (Fin.natAdd n 0) σ - p) * f (σ ∘ Fin.castAdd 2))

theorem nuTDeriv2Gen_def {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (f : (Fin n → Config N S) → ℝ) : nuTDeriv2Gen hN β D h p q t f =
      (β ^ 2 / 2) * ∑ k : Fin n, ∑ l : Fin n, nuTDerivGen hN β D h p q t
          (fun σ : Fin n → Config N S ↦
            lastSpinProd hN k l σ * (overlapMinus hN k l σ - targetOverlapGen p q k l) * f σ) -
        β ^ 2 * ∑ k : Fin n, ∑ l : Fin n, nuTDerivGen hN β D h p q t
          (fun σ : Fin (n + n) → Config N S ↦
            lastSpinProd hN (Fin.castAdd n k) (Fin.natAdd n l) σ *
              (overlapMinus hN (Fin.castAdd n k) (Fin.natAdd n l) σ - q) * f (σ ∘ Fin.castAdd n)) +
        (β ^ 2 / 2) * (n : ℝ) * ((n : ℝ) + 1) * nuTDerivGen hN β D h p q t
          (fun σ : Fin (n + 2) → Config N S ↦ lastSpinProd hN (Fin.natAdd n 0) (Fin.natAdd n 1) σ *
              (overlapMinus hN (Fin.natAdd n 0) (Fin.natAdd n 1) σ - q) * f (σ ∘ Fin.castAdd 2)) -
        (β ^ 2 / 2) * (n : ℝ) * nuTDerivGen hN β D h p q t (fun σ : Fin (n + 2) → Config N S ↦
          lastSpinProd hN (Fin.natAdd n 0) (Fin.natAdd n 0) σ *
            (overlapMinus hN (Fin.natAdd n 0) (Fin.natAdd n 0) σ - p) *
            f (σ ∘ Fin.castAdd 2)) := by rfl

/-- Continuity of $t \mapsto \mathrm{nuTDeriv2Gen}\;t\;f$ on all of $\mathbb{R}$. -/
theorem continuous_nuTDeriv2Gen {N S n : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ)
    (f : (Fin n → Config N S) → ℝ) : Continuous (fun t : ℝ ↦ nuTDeriv2Gen hN β D h p q t f) := by
  unfold nuTDeriv2Gen; have hc := @continuous_nuTDerivGen N S; fun_prop

/-- Second-order differentiability: $s \mapsto \mathrm{nuTDerivGen}\;s\;f$ has derivative
`nuTDeriv2Gen hN β D h p q t f` at every $t \in (0, 1)$ when $1 \le N$ and $0 \le q$. -/
theorem hasDerivAt_nuTDerivGen {N S n : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ) (hq : 0 ≤ q)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (f : (Fin n → Config N S) → ℝ) :
    HasDerivAt (fun s ↦ nuTDerivGen hN β D h p q s f) (nuTDeriv2Gen hN β D h p q t f) t := by
  simp_rw [nuTDerivGen_def]; exact ((((HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦
        hasDerivAt_nuT_gen hN β D h p q hq ht (fun σ : Fin n → Config N S ↦
          lastSpinProd hN k l σ * (overlapMinus hN k l σ - targetOverlapGen p q k l) * f σ))
      |>.const_mul (β ^ 2 / 2)).sub ((HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦
        hasDerivAt_nuT_gen hN β D h p q hq ht (fun σ : Fin (n + n) → Config N S ↦
          lastSpinProd hN (Fin.castAdd n k) (Fin.natAdd n l) σ *
            (overlapMinus hN (Fin.castAdd n k) (Fin.natAdd n l) σ - q) *
            f (σ ∘ Fin.castAdd n))).const_mul (β ^ 2))).add
    ((hasDerivAt_nuT_gen hN β D h p q hq ht (fun σ : Fin (n + 2) → Config N S ↦
      lastSpinProd hN (Fin.natAdd n 0) (Fin.natAdd n 1) σ *
        (overlapMinus hN (Fin.natAdd n 0) (Fin.natAdd n 1) σ - q) *
        f (σ ∘ Fin.castAdd 2))).const_mul ((β ^ 2 / 2) * (n : ℝ) * ((n : ℝ) + 1)))).sub
    ((hasDerivAt_nuT_gen hN β D h p q hq ht (fun σ : Fin (n + 2) → Config N S ↦
      lastSpinProd hN (Fin.natAdd n 0) (Fin.natAdd n 0) σ *
        (overlapMinus hN (Fin.natAdd n 0) (Fin.natAdd n 0) σ - p) *
        f (σ ∘ Fin.castAdd 2))).const_mul ((β ^ 2 / 2) * (n : ℝ)))

/-- Second-order cavity interpolation remainder bound
$|\nu(f) - \nu_0(f) - \nu'_0(f)| \le M_2$ whenever $|\nu''_t(f)| \le M_2$ uniformly on
$t \in (0, 1)$. -/
theorem abs_nu_sub_nuT_zero_sub_deriv_le {N S n : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ) (hq : 0 ≤ q)
    {f : (Fin n → Config N S) → ℝ} {M₂ : ℝ}
    (hM₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |nuTDeriv2Gen hN β D h p q t f| ≤ M₂) :
    |nu β D h f - nuT hN β D h p q 0 f - nuTZeroDeriv hN β D h p q f| ≤ M₂ := by
  let g : ℝ → ℝ :=
    fun t ↦ nuT hN β D h p q t f - nuT hN β D h p q 0 f - t * nuTZeroDeriv hN β D h p q f
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    ((continuousOn_nuT hN β D h p q f).sub continuousOn_const).sub
      (continuousOn_id.mul continuousOn_const)
  obtain ⟨c, hc, hslope1⟩ := exists_hasDerivAt_eq_slope g
    (fun t ↦ nuTDerivGen hN β D h p q t f - nuTZeroDeriv hN β D h p q f) zero_lt_one hg_cont
    (fun t ht ↦ (((hasDerivAt_nuT_gen hN β D h p q hq ht f).sub (hasDerivAt_const t _)).sub
      ((hasDerivAt_id t).mul_const _)).congr_deriv (by ring))
  obtain ⟨d, hd, hslope2⟩ := exists_hasDerivAt_eq_slope (nuTDerivGen hN β D h p q · f)
    (nuTDeriv2Gen hN β D h p q · f) hc.1 ((continuous_nuTDerivGen hN β D h p q f).continuousOn.mono
      fun _ ht ↦ Set.Icc_subset_Icc_right hc.2.le ht)
    (fun _ ht ↦ hasDerivAt_nuTDerivGen hN β D h p q hq ⟨ht.1, ht.2.trans hc.2⟩ f)
  have heq : nu β D h f - nuT hN β D h p q 0 f - nuTZeroDeriv hN β D h p q f =
      c * nuTDeriv2Gen hN β D h p q d f := by
    have h1 : g 1 - g 0 = nuTDerivGen hN β D h p q c f - nuTZeroDeriv hN β D h p q f := by
      rw [hslope1]; simp
    have hg0 : g 0 = 0 := by simp [g]
    have hg1 : g 1 = nu β D h f - nuT hN β D h p q 0 f - nuTZeroDeriv hN β D h p q f := by
      dsimp [g]; rw [nuT_one_eq_nu, one_mul]
    rw [← hg1, ← sub_zero (g 1), ← hg0, h1, nuTZeroDeriv_def, hslope2, sub_zero]
    field_simp [hc.1.ne']
  rw [heq, abs_mul, abs_of_pos hc.1]
  exact (mul_le_mul hc.2.le (hM₂ d ⟨hd.1, hd.2.trans hc.2⟩) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul M₂)

/-- Symmetric second-order cavity interpolation remainder bound
$|\nu_0(f) + \nu'_0(f) - \nu(f)| \le M_2$ matching `\label{eq:2nd approx}`. -/
theorem abs_nuT_zero_add_deriv_sub_nu_le {N S n : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ) (hq : 0 ≤ q)
    {f : (Fin n → Config N S) → ℝ} {M₂ : ℝ}
    (hM₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |nuTDeriv2Gen hN β D h p q t f| ≤ M₂) :
    |nuT hN β D h p q 0 f + nuTZeroDeriv hN β D h p q f - nu β D h f| ≤ M₂ := by
  have heq : nuT hN β D h p q 0 f + nuTZeroDeriv hN β D h p q f - nu β D h f =
      -(nu β D h f - nuT hN β D h p q 0 f - nuTZeroDeriv hN β D h p q f) := by ring
  rw [heq, abs_neg]; exact abs_nu_sub_nuT_zero_sub_deriv_le hN β D h p q hq hM₂

end Papers.arxiv_2312_15774
