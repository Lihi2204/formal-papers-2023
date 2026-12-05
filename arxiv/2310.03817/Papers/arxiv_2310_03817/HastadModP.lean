module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Barcelo, Alexander Kozachinskiy,
   Anthony Widjaja Lin, Vladimir Podolskii, "Logical Languages Accepted by Transformer Encoders
   with Hard Attention", arXiv:2310.03817, https://arxiv.org/abs/2310.03817. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded

import Cslib.Computability.Circuit.Composition
import CslibFrontier.Computability.Circuit.Boolean.AC0
import CslibFrontier.Computability.Circuit.Boolean.Hastad
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Pi
import Mathlib.Tactic.Positivity

/-!
# Håstad `MOD_p` Lower Bound and Literal-Wire Circuit Substitutions

This helper module supports `BarringtonAC0.lean` for Corollary 1 (`main.tex:441-444`) of
`arXiv:2310.03817`:

- `hammingWeight`, `not_shallow_mod_p`, `two_pow_le_size_of_computes_mod_p`: exponential circuit
  size lower bound for constant-depth unbounded-fan-in Boolean circuits solving the `MOD_p`
  promise problem (`p ≥ 2`), derived from `CslibFrontier.Computability.Circuit.Boolean.Hastad`.
- `substWires` with evaluation, depth, and size bounds: literal-wire substitution into an
  unbounded-fan-in Boolean circuit.

All declarations live inside `namespace Papers.arxiv_2310_03817`.
-/

public section

namespace Papers.arxiv_2310_03817

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean

/-- A decision tree of depth `d` on `BitString m` is determined at any input `y₀` by at most `d`
queried coordinates. -/
private theorem decisionTree_exists_cert {m : ℕ} (t : DecisionTree (Fin m) Bool)
    (y₀ : BitString m) :
    ∃ Q : Finset (Fin m), Q.card ≤ t.depth ∧
      ∀ y : BitString m, (∀ i ∈ Q, y i = y₀ i) → t.eval y = t.eval y₀ := by
  induction t with
  | leaf c =>
    exact ⟨∅, Nat.zero_le _, fun _ _ ↦ rfl⟩
  | node q lo hi ih_lo ih_hi =>
    cases hq : y₀ q with
    | false =>
      obtain ⟨Q, hQcard, hQeq⟩ := ih_lo
      refine ⟨insert q Q, ?_, fun y hy ↦ ?_⟩
      · calc (insert q Q).card ≤ Q.card + 1 := Finset.card_insert_le q Q
          _ ≤ lo.depth + 1 := Nat.add_le_add_right hQcard 1
          _ ≤ max lo.depth hi.depth + 1 := Nat.add_le_add_right (le_max_left _ _) 1
      · have hyq : y q = false := (hy q (Finset.mem_insert_self q Q)).trans hq
        simp only [DecisionTree.eval, hyq, hq]
        exact hQeq y fun i hi ↦ hy i (Finset.mem_insert_of_mem hi)
    | true =>
      obtain ⟨Q, hQcard, hQeq⟩ := ih_hi
      refine ⟨insert q Q, ?_, fun y hy ↦ ?_⟩
      · calc (insert q Q).card ≤ Q.card + 1 := Finset.card_insert_le q Q
          _ ≤ hi.depth + 1 := Nat.add_le_add_right hQcard 1
          _ ≤ max lo.depth hi.depth + 1 := Nat.add_le_add_right (le_max_right _ _) 1
      · have hyq : y q = true := (hy q (Finset.mem_insert_self q Q)).trans hq
        simp only [DecisionTree.eval, hyq, hq]
        exact hQeq y fun i hi ↦ hy i (Finset.mem_insert_of_mem hi)

/-- Hamming weight (number of `true` bits) of a `BitString m`. -/
def hammingWeight {m : ℕ} (x : BitString m) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ x i = true).card

/-- Unfolding characterization of `hammingWeight`. -/
theorem hammingWeight_eq {m : ℕ} (x : BitString m) :
    hammingWeight x = (Finset.univ.filter fun i : Fin m ↦ x i = true).card := by
  rfl

/-- A `MOD_p` promise function (`p ≥ 2`) is not `s`-shallow under any restriction `ρ` leaving at
least `s + p` free coordinates. -/
private theorem not_shallow_mod_p {m p s : ℕ} (hp : 2 ≤ p) {b₀ : Bool}
    {f : BitString m → Bool}
    (hf0 : ∀ x : BitString m, hammingWeight x % p = 0 → f x = b₀)
    (hf1 : ∀ x : BitString m, hammingWeight x % p = 1 → f x = !b₀)
    {ρ : PartialAssignment (Fin m)} (hfree : s + p ≤ ρ.free.card) :
    ¬ Shallow s ρ f := by
  intro hsh
  obtain ⟨t, ht_eval, ht_depth⟩ := hsh.exists_tree
  let y₀ : BitString m := fun _ ↦ false
  obtain ⟨Q, hQcard, hQeq⟩ := decisionTree_exists_cert t y₀
  let R : Finset (Fin m) := ρ.free \ Q
  have hRcard : p ≤ R.card := by
    have h1 : ρ.free.card ≤ R.card + Q.card := by
      calc ρ.free.card ≤ (R ∪ Q).card :=
            Finset.card_le_card fun i hi ↦ by
              by_cases hq : i ∈ Q
              · exact Finset.mem_union_right _ hq
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, hq⟩)
        _ ≤ R.card + Q.card := Finset.card_union_le R Q
    omega
  let baseOnes : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ ρ i = some true
  let c₀ : ℕ := baseOnes.card
  let k₀ : ℕ := (p - c₀ % p) % p
  let k₁ : ℕ := (p + 1 - c₀ % p) % p
  have hk₀_le : k₀ ≤ R.card := le_trans (le_of_lt (Nat.mod_lt _ (by omega))) hRcard
  have hk₁_le : k₁ ≤ R.card := le_trans (le_of_lt (Nat.mod_lt _ (by omega))) hRcard
  obtain ⟨A₀, hA₀sub, hA₀card⟩ := Finset.exists_subset_card_eq hk₀_le
  obtain ⟨A₁, hA₁sub, hA₁card⟩ := Finset.exists_subset_card_eq hk₁_le
  have hwt : ∀ A : Finset (Fin m), A ⊆ R →
      hammingWeight (ρ.fill fun i ↦ decide (i ∈ A)) = c₀ + A.card := by
    intro A hA
    have hdisj : Disjoint baseOnes A := by
      rw [Finset.disjoint_left]
      intro i hiB hiA
      have hsome : ρ i = some true := (Finset.mem_filter.mp hiB).2
      have hnone : ρ i = none := PartialAssignment.mem_free.mp (Finset.mem_sdiff.mp (hA hiA)).1
      rw [hsome] at hnone
      cases hnone
    have heq : (Finset.univ.filter fun i : Fin m ↦ ρ.fill (fun j ↦ decide (j ∈ A)) i = true) =
        baseOnes ∪ A := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, baseOnes]
      cases hρ : ρ i with
      | none =>
        simp [PartialAssignment.fill, hρ]
      | some b =>
        have hnotA : i ∉ A := fun hiA ↦ by
          have hnone : ρ i = none :=
            PartialAssignment.mem_free.mp (Finset.mem_sdiff.mp (hA hiA)).1
          rw [hρ] at hnone
          cases hnone
        simp [PartialAssignment.fill, hρ, hnotA]
    rw [hammingWeight, heq, Finset.card_union_of_disjoint hdisj]
  have hagree : ∀ A : Finset (Fin m), A ⊆ R →
      f (ρ.fill fun i ↦ decide (i ∈ A)) = t.eval y₀ := by
    intro A hA
    rw [← ht_eval]
    exact hQeq _ fun i hiQ ↦ by
      have hnotA : i ∉ A := fun hiA ↦ (Finset.mem_sdiff.mp (hA hiA)).2 hiQ
      simp [y₀, hnotA]
  have hmod0 : (c₀ + k₀) % p = 0 := by
    have hlt : c₀ % p < p := Nat.mod_lt c₀ (by omega)
    have h1 : (c₀ + k₀) % p = (c₀ % p + (p - c₀ % p)) % p := by simp [k₀, Nat.add_mod]
    rw [h1, Nat.add_sub_of_le (le_of_lt hlt), Nat.mod_self]
  have hmod1 : (c₀ + k₁) % p = 1 := by
    have hlt : c₀ % p < p := Nat.mod_lt c₀ (by omega)
    have h1 : (c₀ + k₁) % p = (c₀ % p + (p + 1 - c₀ % p)) % p := by simp [k₁, Nat.add_mod]
    rw [h1, show c₀ % p + (p + 1 - c₀ % p) = p + 1 by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  have h0 := hf0 (ρ.fill fun i ↦ decide (i ∈ A₀)) (by rw [hwt A₀ hA₀sub, hA₀card]; exact hmod0)
  have h1 := hf1 (ρ.fill fun i ↦ decide (i ∈ A₁)) (by rw [hwt A₁ hA₁sub, hA₁card]; exact hmod1)
  rw [hagree A₀ hA₀sub] at h0
  rw [hagree A₁ hA₁sub] at h1
  rw [h0] at h1
  cases b₀ <;> simp at h1

/-- Håstad's circuit size lower bound for `MOD_p` promise functions (`p ≥ 2`). -/
theorem two_pow_le_size_of_computes_mod_p {m p s : ℕ} (hp : 2 ≤ p) {b₀ : Bool}
    {f : BitString m → Bool}
    (hf0 : ∀ x : BitString m, hammingWeight x % p = 0 → f x = b₀)
    (hf1 : ∀ x : BitString m, hammingWeight x % p = 1 → f x = !b₀)
    {C : Circuit Unbounded.signature m 1}
    (hC : C.Computes Unbounded.interpretation (single f))
    (hs : 2 ≤ s) (hm : (s + p) * (16 * s + 1) ^ C.depth ≤ m) :
    2 ^ s ≤ C.size := by
  by_contra hlt_size
  have hS : C.size < 2 ^ s := not_le.mp hlt_size
  have hm_s : s * (16 * s + 1) ^ C.depth ≤ m :=
    le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right s p)) hm
  set ℓ := m / (16 * s + 1) ^ C.depth
  have h := Unbounded.two_pow_mul_card_filter_exists_not_shallow_le (p := C.program) hs hm_s
    C.depth le_rfl
  have hW : 0 < (PartialAssignment.withFree (Fin m) ℓ).card := by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    exact Nat.mul_pos (Nat.choose_pos (Nat.div_le_self _ _)) (by positivity)
  have hlt : (Finset.filter (fun ρ ↦ ∃ k, C.program.depths k ≤ C.depth ∧
      ¬ Shallow s ρ fun x ↦ C.program.eval Unbounded.interpretation x k)
      (PartialAssignment.withFree (Fin m) ℓ)).card <
      (PartialAssignment.withFree (Fin m) ℓ).card :=
    Nat.lt_of_mul_lt_mul_left (a := 2 ^ s) (h.trans_lt
      (Nat.mul_lt_mul_of_pos_right
        ((Finset.card_filter_le _ _).trans_lt (by simpa using hS)) hW))
  obtain ⟨ρ, hρ, hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hout := Unbounded.shallow_output hs fun k hk ↦
    by_contra fun hdeep ↦ hgood (Finset.mem_filter.mpr ⟨hρ, k, hk, hdeep⟩)
  have hfun : (fun x ↦ C.program.trace Unbounded.interpretation x (C.outputs 0)) = f :=
    funext fun x ↦ congrFun (hC x) 0
  rw [hfun] at hout
  have hfree : s + p ≤ ρ.free.card := by
    rw [PartialAssignment.mem_withFree.mp hρ]
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr hm
  exact not_shallow_mod_p hp hf0 hf1 hfree hout

/-- A single-wire gadget computing either a constant `b`, input bit `x i`, or negated bit `!x i`. -/
private def wireGadget {m : ℕ} : Bool ⊕ (Fin m × Bool) → Circuit Unbounded.signature m 1
  | .inl b => Unbounded.constCircuit (Signature.Hom.id Unbounded.signature) b
  | .inr (i, false) => Circuit.wiring Unbounded.signature (fun _ ↦ i)
  | .inr (i, true) =>
      Unbounded.notCircuit (Signature.Hom.id Unbounded.signature)
        (Circuit.wiring Unbounded.signature (fun _ ↦ i))

private theorem eval_wireGadget {m : ℕ} (g : Bool ⊕ (Fin m × Bool)) (x : BitString m) :
    (wireGadget g).eval Unbounded.interpretation x 0 =
      match g with
      | .inl b => b
      | .inr (i, false) => x i
      | .inr (i, true) => !x i := by
  cases g with
  | inl b =>
    simp [wireGadget, Unbounded.eval_constCircuit]
  | inr p =>
    rcases p with ⟨i, neg⟩
    cases neg <;> simp [wireGadget, Unbounded.eval_notCircuit, Circuit.eval_wiring]

private theorem size_wireGadget_le {m : ℕ} (g : Bool ⊕ (Fin m × Bool)) :
    (wireGadget g).size ≤ 1 := by
  cases g with
  | inl b => simp [wireGadget, Unbounded.size_constCircuit]
  | inr p =>
    rcases p with ⟨i, neg⟩
    cases neg
    · simp [wireGadget, Circuit.size_wiring]
    · simp [wireGadget, Unbounded.size_notCircuit, Circuit.size_wiring]

private theorem depth_wireGadget_le {m : ℕ} (g : Bool ⊕ (Fin m × Bool)) :
    (wireGadget g).depth ≤ 1 := by
  cases g with
  | inl b => exact Unbounded.depth_constCircuit_le b
  | inr p =>
    rcases p with ⟨i, neg⟩
    cases neg
    · simp [wireGadget, Circuit.depth_wiring]
    · exact (Unbounded.depth_notCircuit_le _).trans (by simp [Circuit.depth_wiring])

/-- Compose a circuit `C` on `N` inputs with a literal-wire substitution `g` from `m` inputs. -/
def substWires {m N : ℕ} (C : Circuit Unbounded.signature N 1)
    (g : Fin N → Bool ⊕ (Fin m × Bool)) : Circuit Unbounded.signature m 1 :=
  C.comp (Circuit.pi fun j ↦ wireGadget (g j))

/-- Evaluation of `substWires`. -/
theorem eval_substWires {m N : ℕ} (C : Circuit Unbounded.signature N 1)
    (g : Fin N → Bool ⊕ (Fin m × Bool)) (x : BitString m) :
    (substWires C g).eval Unbounded.interpretation x 0 =
      C.eval Unbounded.interpretation (fun j ↦
        match g j with
        | .inl b => b
        | .inr (i, false) => x i
        | .inr (i, true) => !x i) 0 := by
  simp only [substWires, Circuit.eval_comp, Circuit.eval_pi]
  congr 1
  funext j
  exact eval_wireGadget (g j) x

/-- Depth bound for `substWires`. -/
theorem depth_substWires_le {m N : ℕ} (C : Circuit Unbounded.signature N 1)
    (g : Fin N → Bool ⊕ (Fin m × Bool)) :
    (substWires C g).depth ≤ C.depth + 1 :=
  (Circuit.depth_comp_le _ _).trans
    (Nat.add_le_add_left (Circuit.depth_pi_le _ fun j ↦ depth_wireGadget_le (g j)) _)

/-- Size bound for `substWires`. -/
theorem size_substWires_le {m N : ℕ} (C : Circuit Unbounded.signature N 1)
    (g : Fin N → Bool ⊕ (Fin m × Bool)) :
    (substWires C g).size ≤ N + C.size := by
  rw [substWires, Circuit.size_comp, Circuit.size_pi]
  have hsum : ∑ j : Fin N, (wireGadget (g j)).size ≤ N := by
    calc ∑ j : Fin N, (wireGadget (g j)).size
        ≤ ∑ _ : Fin N, 1 := Finset.sum_le_sum fun j _ ↦ size_wireGadget_le (g j)
      _ = N := by simp
  omega

end Papers.arxiv_2310_03817
