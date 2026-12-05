module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arto Salomaa, Kai Salomaa, Taylor J. Smith,
   "Descriptional Complexity of Finite Automata -- Selected Highlights", arXiv:2301.03708,
   https://arxiv.org/abs/2301.03708, DOI: https://doi.org/10.46298/fi.10876. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03708.Defs

import Mathlib.Computability.Primrec.List
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Dioph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Elementary `ℕ`-Equation Circuits and Fixed Diophantine Gadgets

This module defines elementary `ℕ`-equation circuits (`NatEq`), proves via
`Mathlib.NumberTheory.Dioph` that every `k`-ary Diophantine relation admits a finite `NatEq`
circuit, and extracts two fixed constant circuits:
- `powCircuit`: verifying `z = x ^ y` (from `Dioph.pow_dioph`);
- `maskCircuit`: verifying bitwise inclusion `MaskRel a b` (`∀ j, a.testBit j = true →
  b.testBit j = true`), proved Diophantine via Lucas's theorem mod 2 and base-`(2^b + 1)`
  binomial extraction.
-/

public section

namespace Papers.arxiv_2301_03708

/-! ## 1. Elementary `ℕ`-Equation Circuits (`NatEq`) -/

/-- Elementary equations over `ℕ`-valued wires indexed by `ℕ`. -/
inductive NatEq : Type where
  /-- Wire `a` equals constant `c`. -/
  | const (a c : ℕ)
  /-- Wire `a` equals wire `b`. -/
  | copy (a b : ℕ)
  /-- Sum of wires `a` and `b` equals wire `c`. -/
  | add (a b c : ℕ)
  /-- Product of wires `a` and `b` equals wire `c`. -/
  | mul (a b c : ℕ)
  deriving DecidableEq

/-- Semantics of an elementary `ℕ`-equation on an assignment `y : ℕ → ℕ`. -/
def NatEq.holds (y : ℕ → ℕ) : NatEq → Prop
  | .const a c => y a = c
  | .copy a b => y a = y b
  | .add a b c => y a + y b = y c
  | .mul a b c => y a * y b = y c

@[simp]
theorem NatEq.holds_const (y : ℕ → ℕ) (a c : ℕ) : (NatEq.const a c).holds y ↔ y a = c := by
  rfl

@[simp]
theorem NatEq.holds_copy (y : ℕ → ℕ) (a b : ℕ) : (NatEq.copy a b).holds y ↔ y a = y b := by
  rfl

@[simp]
theorem NatEq.holds_add (y : ℕ → ℕ) (a b c : ℕ) :
    (NatEq.add a b c).holds y ↔ y a + y b = y c := by
  rfl

@[simp]
theorem NatEq.holds_mul (y : ℕ → ℕ) (a b c : ℕ) :
    (NatEq.mul a b c).holds y ↔ y a * y b = y c := by
  rfl

/-- Strict upper bound on all wire indices occurring in an equation. -/
def NatEq.bound : NatEq → ℕ
  | .const a _ => a + 1
  | .copy a b => max a b + 1
  | .add a b c => max a (max b c) + 1
  | .mul a b c => max a (max b c) + 1

@[simp]
theorem NatEq.bound_const (a c : ℕ) : (NatEq.const a c).bound = a + 1 := by rfl

@[simp]
theorem NatEq.bound_copy (a b : ℕ) : (NatEq.copy a b).bound = max a b + 1 := by rfl

@[simp]
theorem NatEq.bound_add (a b c : ℕ) : (NatEq.add a b c).bound = max a (max b c) + 1 := by rfl

@[simp]
theorem NatEq.bound_mul (a b c : ℕ) : (NatEq.mul a b c).bound = max a (max b c) + 1 := by rfl

/-- Reindex all wire indices occurring in a `NatEq` via `f : ℕ → ℕ`. -/
def NatEq.remap (f : ℕ → ℕ) : NatEq → NatEq
  | .const a c => .const (f a) c
  | .copy a b => .copy (f a) (f b)
  | .add a b c => .add (f a) (f b) (f c)
  | .mul a b c => .mul (f a) (f b) (f c)

theorem NatEq.holds_remap (f : ℕ → ℕ) (y : ℕ → ℕ) (eq : NatEq) :
    (eq.remap f).holds y ↔ eq.holds (y ∘ f) := by
  cases eq <;> rfl

theorem NatEq.bound_remap_le {f : ℕ → ℕ} {n m : ℕ} (hf : ∀ i < n, f i < m)
    {eq : NatEq} (heq : eq.bound ≤ n) : (eq.remap f).bound ≤ m := by
  cases eq with
  | const a c =>
    simp only [NatEq.bound, NatEq.remap] at heq ⊢
    exact hf a (by omega)
  | copy a b =>
    simp only [NatEq.bound, NatEq.remap] at heq ⊢
    have h1 := hf a (by omega); have h2 := hf b (by omega); omega
  | add a b c =>
    simp only [NatEq.bound, NatEq.remap] at heq ⊢
    have h1 := hf a (by omega); have h2 := hf b (by omega); have h3 := hf c (by omega); omega
  | mul a b c =>
    simp only [NatEq.bound, NatEq.remap] at heq ⊢
    have h1 := hf a (by omega); have h2 := hf b (by omega); have h3 := hf c (by omega); omega

theorem NatEq.holds_congr {y₁ y₂ : ℕ → ℕ} {eq : NatEq}
    (h : ∀ i < eq.bound, y₁ i = y₂ i) : eq.holds y₁ ↔ eq.holds y₂ := by
  cases eq with
  | const a c =>
    simp only [NatEq.bound, NatEq.holds_const] at h ⊢
    rw [h a (by omega)]
  | copy a b =>
    simp only [NatEq.bound, NatEq.holds_copy] at h ⊢
    rw [h a (by omega), h b (by omega)]
  | add a b c =>
    simp only [NatEq.bound, NatEq.holds_add] at h ⊢
    rw [h a (by omega), h b (by omega), h c (by omega)]
  | mul a b c =>
    simp only [NatEq.bound, NatEq.holds_mul] at h ⊢
    rw [h a (by omega), h b (by omega), h c (by omega)]

/-- Exact bijection encoding `NatEq` as a sum of `ℕ`-tuples for `Primcodable`. -/
def natEqEquiv : NatEq ≃ (ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) where
  toFun
    | .const a c => Sum.inl (a, c)
    | .copy a b => Sum.inr (Sum.inl (a, b))
    | .add a b c => Sum.inr (Sum.inr (Sum.inl (a, b, c)))
    | .mul a b c => Sum.inr (Sum.inr (Sum.inr (a, b, c)))
  invFun
    | Sum.inl (a, c) => .const a c
    | Sum.inr (Sum.inl (a, b)) => .copy a b
    | Sum.inr (Sum.inr (Sum.inl (a, b, c))) => .add a b c
    | Sum.inr (Sum.inr (Sum.inr (a, b, c))) => .mul a b c
  left_inv eq := by cases eq <;> rfl
  right_inv x := by rcases x with ⟨a, c⟩ | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rfl

instance instPrimcodableNatEq : Primcodable NatEq :=
  Primcodable.ofEquiv _ natEqEquiv

@[simp]
theorem natEqEquiv_const (a c : ℕ) : natEqEquiv (.const a c) = Sum.inl (a, c) := by rfl

@[simp]
theorem natEqEquiv_copy (a b : ℕ) : natEqEquiv (.copy a b) = Sum.inr (Sum.inl (a, b)) := by rfl

@[simp]
theorem natEqEquiv_add (a b c : ℕ) :
    natEqEquiv (.add a b c) = Sum.inr (Sum.inr (Sum.inl (a, b, c))) := by rfl

@[simp]
theorem natEqEquiv_mul (a b c : ℕ) :
    natEqEquiv (.mul a b c) = Sum.inr (Sum.inr (Sum.inr (a, b, c))) := by rfl

theorem primrec₂_natEq_const : Primrec₂ NatEq.const :=
  (Primrec.of_equiv_symm (e := natEqEquiv)).comp
    (Primrec.sumInl.comp (Primrec.pair Primrec.fst Primrec.snd))

theorem primrec₂_natEq_copy : Primrec₂ NatEq.copy :=
  (Primrec.of_equiv_symm (e := natEqEquiv)).comp
    (Primrec.sumInr.comp (Primrec.sumInl.comp (Primrec.pair Primrec.fst Primrec.snd)))

theorem primrec_natEq_add : Primrec fun p : ℕ × ℕ × ℕ => NatEq.add p.1 p.2.1 p.2.2 :=
  (Primrec.of_equiv_symm (e := natEqEquiv)).comp
    (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInl.comp Primrec.id)))

theorem primrec_natEq_mul : Primrec fun p : ℕ × ℕ × ℕ => NatEq.mul p.1 p.2.1 p.2.2 :=
  (Primrec.of_equiv_symm (e := natEqEquiv)).comp
    (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.id)))

private theorem primrec_sum_elim {α β γ σ : Type} [Primcodable α] [Primcodable β]
    [Primcodable γ] [Primcodable σ]
    {f : α → β ⊕ γ} {g : α → β → σ} {h : α → γ → σ}
    (hf : Primrec f) (hg : Primrec fun p : α × β => g p.1 p.2)
    (hh : Primrec fun p : α × γ => h p.1 p.2) :
    Primrec fun a => Sum.elim (g a) (h a) (f a) :=
  (Primrec.sumCasesOn hf hg hh).of_eq fun a => by cases f a <;> rfl

theorem primrec_natEq_bound : Primrec NatEq.bound := by
  have hsum : Primrec fun x : (ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) =>
      Sum.elim (fun p : ℕ × ℕ => p.1 + 1)
        (Sum.elim (fun p : ℕ × ℕ => max p.1 p.2 + 1)
          (Sum.elim (fun p : ℕ × ℕ × ℕ => max p.1 (max p.2.1 p.2.2) + 1)
            (fun p : ℕ × ℕ × ℕ => max p.1 (max p.2.1 p.2.2) + 1))) x :=
    primrec_sum_elim Primrec.id
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (primrec_sum_elim Primrec.snd
        (Primrec.succ.comp
          (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
        (primrec_sum_elim Primrec.snd
          (Primrec.succ.comp (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.nat_max.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
              (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
          (Primrec.succ.comp (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.nat_max.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
              (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))))
  exact (hsum.comp (Primrec.of_equiv (e := natEqEquiv))).of_eq fun eq => by cases eq <;> rfl

/-- Wire-remapping function sending inputs `0 .. inputs.length - 1` to `inputs` and auxiliary wires
`inputs.length + j` to `off + j`. -/
def wireMap (inputs : List ℕ) (off : ℕ) (i : ℕ) : ℕ :=
  if h : i < inputs.length then inputs[i] else off + (i - inputs.length)

theorem wireMap_lt (inputs : List ℕ) (off : ℕ) {i : ℕ} (hi : i < inputs.length) :
    wireMap inputs off i = inputs[i] := by
  simp [wireMap, hi]

theorem wireMap_ge (inputs : List ℕ) (off : ℕ) {i : ℕ} (hi : inputs.length ≤ i) :
    wireMap inputs off i = off + (i - inputs.length) := by
  simp [wireMap, not_lt.mpr hi]

theorem primrec_natEq_remap_wireMap :
    Primrec fun p : (List ℕ × ℕ) × NatEq => NatEq.remap (wireMap p.1.1 p.1.2) p.2 := by
  have hwm : Primrec fun q : (List ℕ × ℕ) × ℕ => wireMap q.1.1 q.1.2 q.2 := by
    have hopt : Primrec fun q : (List ℕ × ℕ) × ℕ =>
        (q.1.1[q.2]?).elim (q.1.2 + (q.2 - q.1.1.length)) id :=
      (Primrec.option_casesOn
        (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.nat_sub.comp Primrec.snd
            (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))))
        Primrec₂.right).of_eq fun q => by cases q.1.1[q.2]? <;> rfl
    refine hopt.of_eq fun ⟨⟨inp, off⟩, i⟩ => ?_
    by_cases hi : i < inp.length
    · simp [wireMap, hi]
    · simp [wireMap, hi]
  have hwm2 {α : Type} [Primcodable α] {f : α → List ℕ × ℕ} {g : α → ℕ}
      (hf : Primrec f) (hg : Primrec g) : Primrec fun a => wireMap (f a).1 (f a).2 (g a) :=
    hwm.comp (Primrec.pair hf hg)
  let W := List ℕ × ℕ
  let S3 := (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)
  let S2 := (ℕ × ℕ) ⊕ S3
  let S1 := (ℕ × ℕ) ⊕ S2
  have h3 : Primrec fun q : W × (ℕ × ℕ × ℕ) =>
      NatEq.add (wireMap q.1.1 q.1.2 q.2.1) (wireMap q.1.1 q.1.2 q.2.2.1)
        (wireMap q.1.1 q.1.2 q.2.2.2) :=
    primrec_natEq_add.comp
      (Primrec.pair (hwm2 Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.pair (hwm2 Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
          (hwm2 Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  have h4 : Primrec fun q : W × (ℕ × ℕ × ℕ) =>
      NatEq.mul (wireMap q.1.1 q.1.2 q.2.1) (wireMap q.1.1 q.1.2 q.2.2.1)
        (wireMap q.1.1 q.1.2 q.2.2.2) :=
    primrec_natEq_mul.comp
      (Primrec.pair (hwm2 Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.pair (hwm2 Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
          (hwm2 Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  have h34 : Primrec fun q : W × S3 =>
      Sum.elim
        (fun p : ℕ × ℕ × ℕ =>
          NatEq.add (wireMap q.1.1 q.1.2 p.1) (wireMap q.1.1 q.1.2 p.2.1)
            (wireMap q.1.1 q.1.2 p.2.2))
        (fun p : ℕ × ℕ × ℕ =>
          NatEq.mul (wireMap q.1.1 q.1.2 p.1) (wireMap q.1.1 q.1.2 p.2.1)
            (wireMap q.1.1 q.1.2 p.2.2)) q.2 :=
    primrec_sum_elim Primrec.snd
      (h3.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
      (h4.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
  have h2 : Primrec fun q : W × (ℕ × ℕ) =>
      NatEq.copy (wireMap q.1.1 q.1.2 q.2.1) (wireMap q.1.1 q.1.2 q.2.2) :=
    primrec₂_natEq_copy.comp
      (hwm2 Primrec.fst (Primrec.fst.comp Primrec.snd))
      (hwm2 Primrec.fst (Primrec.snd.comp Primrec.snd))
  have h234 : Primrec fun q : W × S2 =>
      Sum.elim
        (fun p : ℕ × ℕ => NatEq.copy (wireMap q.1.1 q.1.2 p.1) (wireMap q.1.1 q.1.2 p.2))
        (fun s3 : S3 =>
          Sum.elim
            (fun p : ℕ × ℕ × ℕ =>
              NatEq.add (wireMap q.1.1 q.1.2 p.1) (wireMap q.1.1 q.1.2 p.2.1)
                (wireMap q.1.1 q.1.2 p.2.2))
            (fun p : ℕ × ℕ × ℕ =>
              NatEq.mul (wireMap q.1.1 q.1.2 p.1) (wireMap q.1.1 q.1.2 p.2.1)
                (wireMap q.1.1 q.1.2 p.2.2)) s3) q.2 :=
    primrec_sum_elim Primrec.snd
      (h2.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
      (h34.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
  have h1 : Primrec fun q : W × (ℕ × ℕ) =>
      NatEq.const (wireMap q.1.1 q.1.2 q.2.1) q.2.2 :=
    primrec₂_natEq_const.comp
      (hwm2 Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  have hsum : Primrec fun q : W × S1 =>
      Sum.elim
        (fun p : ℕ × ℕ => NatEq.const (wireMap q.1.1 q.1.2 p.1) p.2)
        (fun s2 : S2 =>
          Sum.elim
            (fun p : ℕ × ℕ => NatEq.copy (wireMap q.1.1 q.1.2 p.1) (wireMap q.1.1 q.1.2 p.2))
            (fun s3 : S3 =>
              Sum.elim
                (fun p : ℕ × ℕ × ℕ =>
                  NatEq.add (wireMap q.1.1 q.1.2 p.1) (wireMap q.1.1 q.1.2 p.2.1)
                    (wireMap q.1.1 q.1.2 p.2.2))
                (fun p : ℕ × ℕ × ℕ =>
                  NatEq.mul (wireMap q.1.1 q.1.2 p.1) (wireMap q.1.1 q.1.2 p.2.1)
                    (wireMap q.1.1 q.1.2 p.2.2)) s3) s2) q.2 :=
    primrec_sum_elim Primrec.snd
      (h1.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
      (h234.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
  exact (hsum.comp (Primrec.pair Primrec.fst
    ((Primrec.of_equiv (e := natEqEquiv)).comp Primrec.snd))).of_eq fun ⟨⟨_, _⟩, eq⟩ => by
      cases eq <;> rfl

/-! ## 2. Compiling Fixed `Dioph` Relations (`PowRel`, `MaskRel`) into `List NatEq` -/

section DiophToNatEq

private theorem poly_exists_natEqs {γ : Type*} (p : Poly γ) :
    ∃ (vs : List γ) (aux : ℕ) (eqs : List NatEq) (pOut nOut : ℕ),
      pOut < vs.length + aux ∧ nOut < vs.length + aux ∧
      (∀ eq ∈ eqs, eq.bound ≤ vs.length + aux) ∧
      ∀ (x : γ → ℕ),
        (∃ a : ℕ → ℕ, (∀ i (hi : i < vs.length), a i = x vs[i]) ∧
          (∀ eq ∈ eqs, eq.holds a) ∧
          (a pOut : ℤ) - (a nOut : ℤ) = p x) ∧
        (∀ a : ℕ → ℕ, (∀ i (hi : i < vs.length), a i = x vs[i]) →
          (∀ eq ∈ eqs, eq.holds a) →
          (a pOut : ℤ) - (a nOut : ℤ) = p x) := by
  induction p using Poly.induction with
  | H1 idx =>
    refine ⟨[idx], 1, [.const 1 0], 0, 1, by simp, by simp, ?_, fun x => ⟨?_, ?_⟩⟩
    · intro eq heq; simp only [List.mem_singleton] at heq; subst heq; simp
    · refine ⟨fun i => if i = 0 then x idx else 0, ?_, ?_, ?_⟩
      · intro i hi; have : i = 0 := by simp at hi; omega
        subst this; simp
      · intro eq heq; simp only [List.mem_singleton] at heq; subst heq; simp
      · simp [Poly.proj_apply]
    · intro a ha heqs
      have h0 : a 0 = x idx := ha 0 (by simp)
      have h1 : a 1 = 0 := heqs (.const 1 0) (by simp)
      simp [h0, h1, Poly.proj_apply]
  | H2 c =>
    by_cases hc : 0 ≤ c
    · refine ⟨[], 2, [.const 0 c.toNat, .const 1 0], 0, 1, by simp, by simp, ?_, fun x => ⟨?_, ?_⟩⟩
      · intro eq heq; simp only [List.mem_cons, List.not_mem_nil, or_false] at heq
        rcases heq with rfl | rfl <;> simp
      · refine ⟨fun i => if i = 0 then c.toNat else 0, by simp, ?_, ?_⟩
        · intro eq heq; simp only [List.mem_cons, List.not_mem_nil, or_false] at heq
          rcases heq with rfl | rfl <;> simp
        · simp [Poly.const_apply, Int.toNat_of_nonneg hc]
      · intro a _ heqs
        have h0 : a 0 = c.toNat := heqs (.const 0 c.toNat) (by simp)
        have h1 : a 1 = 0 := heqs (.const 1 0) (by simp)
        simp [h0, h1, Poly.const_apply, Int.toNat_of_nonneg hc]
    · refine ⟨[], 2, [.const 0 0, .const 1 (-c).toNat], 0, 1, by simp, by simp, ?_,
        fun x => ⟨?_, ?_⟩⟩
      · intro eq heq; simp only [List.mem_cons, List.not_mem_nil, or_false] at heq
        rcases heq with rfl | rfl <;> simp
      · refine ⟨fun i => if i = 1 then (-c).toNat else 0, by simp, ?_, ?_⟩
        · intro eq heq; simp only [List.mem_cons, List.not_mem_nil, or_false] at heq
          rcases heq with rfl | rfl <;> simp
        · have hneg : 0 ≤ -c := by omega
          simp [Poly.const_apply, Int.toNat_of_nonneg hneg]
      · intro a _ heqs
        have h0 : a 0 = 0 := heqs (.const 0 0) (by simp)
        have h1 : a 1 = (-c).toNat := heqs (.const 1 (-c).toNat) (by simp)
        have hneg : 0 ≤ -c := by omega
        simp [h0, h1, Poly.const_apply, Int.toNat_of_nonneg hneg]
  | H3 f g ihf ihg =>
    obtain ⟨vs1, aux1, eqs1, p1, n1, hp1, hn1, hb1, hspec1⟩ := ihf
    obtain ⟨vs2, aux2, eqs2, p2, n2, hp2, hn2, hb2, hspec2⟩ := ihg
    let m1 := vs1.length
    let m2 := vs2.length
    let f1 : ℕ → ℕ := fun i => if i < m1 then i else m1 + m2 + (i - m1)
    let f2 : ℕ → ℕ := fun i => if i < m2 then m1 + i else m1 + m2 + aux1 + (i - m2)
    let N := m1 + m2 + aux1 + aux2
    let pOut := N
    let nOut := N + 1
    let eqs := eqs1.map (NatEq.remap f1) ++ eqs2.map (NatEq.remap f2) ++
      [.add (f1 p1) (f2 n2) pOut, .add (f1 n1) (f2 p2) nOut]
    have hf1_lt : ∀ i < m1 + aux1, f1 i < N := fun i hi => by
      dsimp only [f1, N]; split_ifs <;> omega
    have hf2_lt : ∀ i < m2 + aux2, f2 i < N := fun i hi => by
      dsimp only [f2, N]; split_ifs <;> omega
    refine ⟨vs1 ++ vs2, aux1 + aux2 + 2, eqs, pOut, nOut,
      by simp [pOut, N, m1, m2]; omega, by simp [nOut, N, m1, m2]; omega, ?_, fun x => ⟨?_, ?_⟩⟩
    · intro eq heq
      simp only [eqs, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at heq
      rcases heq with (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | (rfl | rfl)
      · exact (NatEq.bound_remap_le hf1_lt (hb1 e he)).trans (by simp [N, m1, m2]; omega)
      · exact (NatEq.bound_remap_le hf2_lt (hb2 e he)).trans (by simp [N, m1, m2]; omega)
      · have h1 := hf1_lt p1 hp1; have h2 := hf2_lt n2 hn2
        simp only [NatEq.bound, List.length_append]; omega
      · have h1 := hf1_lt n1 hn1; have h2 := hf2_lt p2 hp2
        simp only [NatEq.bound, List.length_append]; omega
    · obtain ⟨a1, ha1_in, ha1_eq, ha1_val⟩ := (hspec1 x).1
      obtain ⟨a2, ha2_in, ha2_eq, ha2_val⟩ := (hspec2 x).1
      let a : ℕ → ℕ := fun i =>
        if i < m1 then a1 i
        else if i < m1 + m2 then a2 (i - m1)
        else if i < m1 + m2 + aux1 then a1 (m1 + (i - (m1 + m2)))
        else if i < N then a2 (m2 + (i - (m1 + m2 + aux1)))
        else if i = pOut then a1 p1 + a2 n2
        else if i = nOut then a1 n1 + a2 p2
        else 0
      have haf1 : ∀ i < m1 + aux1, a (f1 i) = a1 i := fun i hi => by
        dsimp only [a, f1, N]
        by_cases h : i < m1
        · simp [h]
        · have h1 : ¬ (m1 + m2 + (i - m1) < m1) := by omega
          have h2 : ¬ (m1 + m2 + (i - m1) < m1 + m2) := by omega
          have h3 : m1 + m2 + (i - m1) < m1 + m2 + aux1 := by omega
          simp only [h, ↓reduceIte, h1, h2, h3]
          congr 1; omega
      have haf2 : ∀ i < m2 + aux2, a (f2 i) = a2 i := fun i hi => by
        dsimp only [a, f2, N]
        by_cases h : i < m2
        · have h1 : ¬ (m1 + i < m1) := by omega
          have h2 : m1 + i < m1 + m2 := by omega
          simp only [h, ↓reduceIte, h1, h2]
          congr 1; omega
        · have h1 : ¬ (m1 + m2 + aux1 + (i - m2) < m1) := by omega
          have h2 : ¬ (m1 + m2 + aux1 + (i - m2) < m1 + m2) := by omega
          have h3 : ¬ (m1 + m2 + aux1 + (i - m2) < m1 + m2 + aux1) := by omega
          have h4 : m1 + m2 + aux1 + (i - m2) < m1 + m2 + aux1 + aux2 := by omega
          simp only [h, ↓reduceIte, h1, h2, h3, h4]
          congr 1; omega
      have hap : a pOut = a1 p1 + a2 n2 := by
        dsimp only [a, pOut, N]; split_ifs <;> omega
      have han : a nOut = a1 n1 + a2 p2 := by
        dsimp only [a, nOut, pOut, N]; split_ifs <;> omega
      refine ⟨a, ?_, ?_, ?_⟩
      · intro i hi
        by_cases h1 : i < m1
        · simp only [a, h1, ↓reduceIte, List.getElem_append_left h1]
          exact ha1_in i h1
        · have h2 : i < m1 + m2 := by simpa [m1, m2] using hi
          simp only [a, h1, h2, ↓reduceIte, List.getElem_append_right (not_lt.mp h1)]
          exact ha2_in (i - m1) (by omega)
      · intro eq heq
        simp only [eqs, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
          or_false] at heq
        rcases heq with (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | (rfl | rfl)
        · rw [NatEq.holds_remap]
          exact (NatEq.holds_congr fun i hi => haf1 i (lt_of_lt_of_le hi (hb1 e he))).mpr
            (ha1_eq e he)
        · rw [NatEq.holds_remap]
          exact (NatEq.holds_congr fun i hi => haf2 i (lt_of_lt_of_le hi (hb2 e he))).mpr
            (ha2_eq e he)
        · simp only [NatEq.holds_add, haf1 p1 hp1, haf2 n2 hn2, hap]
        · simp only [NatEq.holds_add, haf1 n1 hn1, haf2 p2 hp2, han]
      · rw [hap, han, sub_apply]
        push_cast; linarith
    · intro a ha heqs
      have hv1 : (a (f1 p1) : ℤ) - (a (f1 n1) : ℤ) = f x := by
        apply (hspec1 x).2 (a ∘ f1)
        · intro i hi
          have hfi : f1 i = i := by simp [f1, m1, hi]
          simp only [Function.comp_apply, hfi]
          have h0 := ha i (by simp only [List.length_append]; omega)
          rw [List.getElem_append_left hi] at h0
          exact h0
        · intro e he
          exact (NatEq.holds_remap f1 a e).mp
            (heqs (e.remap f1)
              (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem he))))
      have hv2 : (a (f2 p2) : ℤ) - (a (f2 n2) : ℤ) = g x := by
        apply (hspec2 x).2 (a ∘ f2)
        · intro i hi
          have hfi : f2 i = m1 + i := by simp [f2, m2, hi]
          simp only [Function.comp_apply, hfi]
          have h0 := ha (m1 + i) (by simp only [List.length_append, m1]; omega)
          rw [List.getElem_append_right (by omega : vs1.length ≤ m1 + i)] at h0
          simpa [m1] using h0
        · intro e he
          exact (NatEq.holds_remap f2 a e).mp
            (heqs (e.remap f2)
              (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem he))))
      have hp : a (f1 p1) + a (f2 n2) = a pOut :=
        heqs (.add (f1 p1) (f2 n2) pOut) (List.mem_append_right _ (by simp))
      have hn : a (f1 n1) + a (f2 p2) = a nOut :=
        heqs (.add (f1 n1) (f2 p2) nOut) (List.mem_append_right _ (by simp))
      rw [sub_apply]
      zify at hp hn
      linarith
  | H4 f g ihf ihg =>
    obtain ⟨vs1, aux1, eqs1, p1, n1, hp1, hn1, hb1, hspec1⟩ := ihf
    obtain ⟨vs2, aux2, eqs2, p2, n2, hp2, hn2, hb2, hspec2⟩ := ihg
    let m1 := vs1.length
    let m2 := vs2.length
    let f1 : ℕ → ℕ := fun i => if i < m1 then i else m1 + m2 + (i - m1)
    let f2 : ℕ → ℕ := fun i => if i < m2 then m1 + i else m1 + m2 + aux1 + (i - m2)
    let N := m1 + m2 + aux1 + aux2
    let t1 := N
    let t2 := N + 1
    let t3 := N + 2
    let t4 := N + 3
    let pOut := N + 4
    let nOut := N + 5
    let eqs := eqs1.map (NatEq.remap f1) ++ eqs2.map (NatEq.remap f2) ++
      [.mul (f1 p1) (f2 p2) t1, .mul (f1 n1) (f2 n2) t2,
       .mul (f1 p1) (f2 n2) t3, .mul (f1 n1) (f2 p2) t4,
       .add t1 t2 pOut, .add t3 t4 nOut]
    have hf1_lt : ∀ i < m1 + aux1, f1 i < N := fun i hi => by
      dsimp only [f1, N]; split_ifs <;> omega
    have hf2_lt : ∀ i < m2 + aux2, f2 i < N := fun i hi => by
      dsimp only [f2, N]; split_ifs <;> omega
    refine ⟨vs1 ++ vs2, aux1 + aux2 + 6, eqs, pOut, nOut,
      by simp [pOut, N, m1, m2]; omega, by simp [nOut, N, m1, m2]; omega, ?_, fun x => ⟨?_, ?_⟩⟩
    · intro eq heq
      simp only [eqs, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at heq
      rcases heq with (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact (NatEq.bound_remap_le hf1_lt (hb1 e he)).trans (by simp [N, m1, m2]; omega)
      · exact (NatEq.bound_remap_le hf2_lt (hb2 e he)).trans (by simp [N, m1, m2]; omega)
      · have h1 := hf1_lt p1 hp1; have h2 := hf2_lt p2 hp2
        simp only [NatEq.bound, List.length_append]; omega
      · have h1 := hf1_lt n1 hn1; have h2 := hf2_lt n2 hn2
        simp only [NatEq.bound, List.length_append]; omega
      · have h1 := hf1_lt p1 hp1; have h2 := hf2_lt n2 hn2
        simp only [NatEq.bound, List.length_append]; omega
      · have h1 := hf1_lt n1 hn1; have h2 := hf2_lt p2 hp2
        simp only [NatEq.bound, List.length_append]; omega
      · simp only [NatEq.bound, List.length_append]; omega
      · simp only [NatEq.bound, List.length_append]; omega
    · obtain ⟨a1, ha1_in, ha1_eq, ha1_val⟩ := (hspec1 x).1
      obtain ⟨a2, ha2_in, ha2_eq, ha2_val⟩ := (hspec2 x).1
      let a : ℕ → ℕ := fun i =>
        if i < m1 then a1 i
        else if i < m1 + m2 then a2 (i - m1)
        else if i < m1 + m2 + aux1 then a1 (m1 + (i - (m1 + m2)))
        else if i < N then a2 (m2 + (i - (m1 + m2 + aux1)))
        else match i - N with
        | 0 => a1 p1 * a2 p2
        | 1 => a1 n1 * a2 n2
        | 2 => a1 p1 * a2 n2
        | 3 => a1 n1 * a2 p2
        | 4 => a1 p1 * a2 p2 + a1 n1 * a2 n2
        | 5 => a1 p1 * a2 n2 + a1 n1 * a2 p2
        | _ => 0
      have ha_ge : ∀ r : ℕ, a (N + r) = match r with
          | 0 => a1 p1 * a2 p2
          | 1 => a1 n1 * a2 n2
          | 2 => a1 p1 * a2 n2
          | 3 => a1 n1 * a2 p2
          | 4 => a1 p1 * a2 p2 + a1 n1 * a2 n2
          | 5 => a1 p1 * a2 n2 + a1 n1 * a2 p2
          | _ => 0 := fun r => by
        have h1 : ¬ (N + r < m1) := by dsimp only [N]; omega
        have h2 : ¬ (N + r < m1 + m2) := by dsimp only [N]; omega
        have h3 : ¬ (N + r < m1 + m2 + aux1) := by dsimp only [N]; omega
        have h4 : ¬ (N + r < N) := by omega
        dsimp only [a]
        simp only [h1, h2, h3, h4, ↓reduceIte, Nat.add_sub_cancel_left]
      have haf1 : ∀ i < m1 + aux1, a (f1 i) = a1 i := fun i hi => by
        dsimp only [a, f1, N]
        by_cases h : i < m1
        · simp [h]
        · have h1 : ¬ (m1 + m2 + (i - m1) < m1) := by omega
          have h2 : ¬ (m1 + m2 + (i - m1) < m1 + m2) := by omega
          have h3 : m1 + m2 + (i - m1) < m1 + m2 + aux1 := by omega
          simp only [h, ↓reduceIte, h1, h2, h3]
          congr 1; omega
      have haf2 : ∀ i < m2 + aux2, a (f2 i) = a2 i := fun i hi => by
        dsimp only [a, f2, N]
        by_cases h : i < m2
        · have h1 : ¬ (m1 + i < m1) := by omega
          have h2 : m1 + i < m1 + m2 := by omega
          simp only [h, ↓reduceIte, h1, h2]
          congr 1; omega
        · have h1 : ¬ (m1 + m2 + aux1 + (i - m2) < m1) := by omega
          have h2 : ¬ (m1 + m2 + aux1 + (i - m2) < m1 + m2) := by omega
          have h3 : ¬ (m1 + m2 + aux1 + (i - m2) < m1 + m2 + aux1) := by omega
          have h4 : m1 + m2 + aux1 + (i - m2) < m1 + m2 + aux1 + aux2 := by omega
          simp only [h, ↓reduceIte, h1, h2, h3, h4]
          congr 1; omega
      have hat1 : a t1 = a1 p1 * a2 p2 := ha_ge 0
      have hat2 : a t2 = a1 n1 * a2 n2 := ha_ge 1
      have hat3 : a t3 = a1 p1 * a2 n2 := ha_ge 2
      have hat4 : a t4 = a1 n1 * a2 p2 := ha_ge 3
      have hap : a pOut = a1 p1 * a2 p2 + a1 n1 * a2 n2 := ha_ge 4
      have han : a nOut = a1 p1 * a2 n2 + a1 n1 * a2 p2 := ha_ge 5
      refine ⟨a, ?_, ?_, ?_⟩
      · intro i hi
        by_cases h1 : i < m1
        · simp only [a, h1, ↓reduceIte, List.getElem_append_left h1]
          exact ha1_in i h1
        · have h2 : i < m1 + m2 := by simpa [m1, m2] using hi
          simp only [a, h1, h2, ↓reduceIte, List.getElem_append_right (not_lt.mp h1)]
          exact ha2_in (i - m1) (by omega)
      · intro eq heq
        simp only [eqs, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
          or_false] at heq
        rcases heq with (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | (rfl | rfl | rfl | rfl | rfl | rfl)
        · rw [NatEq.holds_remap]
          exact (NatEq.holds_congr fun i hi => haf1 i (lt_of_lt_of_le hi (hb1 e he))).mpr
            (ha1_eq e he)
        · rw [NatEq.holds_remap]
          exact (NatEq.holds_congr fun i hi => haf2 i (lt_of_lt_of_le hi (hb2 e he))).mpr
            (ha2_eq e he)
        · simp only [NatEq.holds_mul, haf1 p1 hp1, haf2 p2 hp2, hat1]
        · simp only [NatEq.holds_mul, haf1 n1 hn1, haf2 n2 hn2, hat2]
        · simp only [NatEq.holds_mul, haf1 p1 hp1, haf2 n2 hn2, hat3]
        · simp only [NatEq.holds_mul, haf1 n1 hn1, haf2 p2 hp2, hat4]
        · simp only [NatEq.holds_add, hat1, hat2, hap]
        · simp only [NatEq.holds_add, hat3, hat4, han]
      · rw [hap, han, mul_apply, ← ha1_val, ← ha2_val]
        push_cast; ring
    · intro a ha heqs
      have hv1 : (a (f1 p1) : ℤ) - (a (f1 n1) : ℤ) = f x := by
        apply (hspec1 x).2 (a ∘ f1)
        · intro i hi
          have hfi : f1 i = i := by simp [f1, m1, hi]
          simp only [Function.comp_apply, hfi]
          have h0 := ha i (by simp only [List.length_append]; omega)
          rw [List.getElem_append_left hi] at h0
          exact h0
        · intro e he
          exact (NatEq.holds_remap f1 a e).mp
            (heqs (e.remap f1)
              (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem he))))
      have hv2 : (a (f2 p2) : ℤ) - (a (f2 n2) : ℤ) = g x := by
        apply (hspec2 x).2 (a ∘ f2)
        · intro i hi
          have hfi : f2 i = m1 + i := by simp [f2, m2, hi]
          simp only [Function.comp_apply, hfi]
          have h0 := ha (m1 + i) (by simp only [List.length_append, m1]; omega)
          rw [List.getElem_append_right (by omega : vs1.length ≤ m1 + i)] at h0
          simpa [m1] using h0
        · intro e he
          exact (NatEq.holds_remap f2 a e).mp
            (heqs (e.remap f2)
              (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem he))))
      have ht1 : a (f1 p1) * a (f2 p2) = a t1 :=
        heqs (.mul (f1 p1) (f2 p2) t1) (List.mem_append_right _ (by simp))
      have ht2 : a (f1 n1) * a (f2 n2) = a t2 :=
        heqs (.mul (f1 n1) (f2 n2) t2) (List.mem_append_right _ (by simp))
      have ht3 : a (f1 p1) * a (f2 n2) = a t3 :=
        heqs (.mul (f1 p1) (f2 n2) t3) (List.mem_append_right _ (by simp))
      have ht4 : a (f1 n1) * a (f2 p2) = a t4 :=
        heqs (.mul (f1 n1) (f2 p2) t4) (List.mem_append_right _ (by simp))
      have hp : a t1 + a t2 = a pOut :=
        heqs (.add t1 t2 pOut) (List.mem_append_right _ (by simp))
      have hn : a t3 + a t4 = a nOut :=
        heqs (.add t3 t4 nOut) (List.mem_append_right _ (by simp))
      rw [mul_apply, ← hv1, ← hv2]
      zify at ht1 ht2 ht3 ht4 hp hn
      nlinarith

/-- Every `k`-ary `Dioph` set admits a finite `List NatEq` circuit on wires `0 .. k + aux - 1`
whose first `k` wires represent the input tuple `v : Fin k → ℕ`. -/
private theorem dioph_exists_natEqs {k : ℕ} {S : Set (Fin k → ℕ)} (hS : Dioph S) :
    ∃ (aux : ℕ) (eqs : List NatEq),
      (∀ eq ∈ eqs, eq.bound ≤ k + aux) ∧
      ∀ v : Fin k → ℕ, v ∈ S ↔
        ∃ a : ℕ → ℕ, (∀ j : Fin k, a j.1 = v j) ∧ ∀ eq ∈ eqs, eq.holds a := by
  classical
  obtain ⟨β, p, hp⟩ := hS
  obtain ⟨vs, aux0, eqs0, pOut, nOut, hpOut, hnOut, hbd0, hspec0⟩ := poly_exists_natEqs p
  let bs : List β :=
    (vs.filterMap fun s => match s with | Sum.inl _ => none | Sum.inr b => some b).dedup
  let f : ℕ → ℕ := fun i =>
    if hi : i < vs.length then
      match vs[i] with
      | Sum.inl j => j.1
      | Sum.inr b => k + bs.idxOf b
    else k + bs.length + (i - vs.length)
  have hf_lt : ∀ i < vs.length + aux0, f i < k + (bs.length + aux0) := fun i hi => by
    dsimp only [f]
    split_ifs with h1
    · cases hvs : vs[i] with
      | inl j => dsimp only; omega
      | inr b =>
        dsimp only
        have hmem : b ∈ bs := by
          simp only [bs, List.mem_dedup, List.mem_filterMap]
          exact ⟨vs[i], List.getElem_mem h1, by simp [hvs]⟩
        have hidx : bs.idxOf b < bs.length := List.idxOf_lt_length_of_mem hmem
        omega
    · omega
  let eqs := eqs0.map (NatEq.remap f) ++ [.copy (f pOut) (f nOut)]
  refine ⟨bs.length + aux0, eqs, ?_, fun v => ?_⟩
  · intro eq heq
    simp only [eqs, List.mem_append, List.mem_map, List.mem_singleton] at heq
    rcases heq with ⟨e, he, rfl⟩ | rfl
    · exact NatEq.bound_remap_le hf_lt (hbd0 e he)
    · have h1 := hf_lt pOut hpOut; have h2 := hf_lt nOut hnOut
      simp only [NatEq.bound]; omega
  · rw [hp v]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨a0, ha0_in, ha0_eq, ha0_val⟩ := (hspec0 (Sum.elim v t)).1
      let a : ℕ → ℕ := fun r =>
        if hr : r < k then v ⟨r, hr⟩
        else if hr2 : r < k + bs.length then t bs[r - k]
        else a0 (vs.length + (r - (k + bs.length)))
      have haf : ∀ i < vs.length + aux0, a (f i) = a0 i := fun i hi => by
        by_cases h1 : i < vs.length
        · cases hvs : vs[i] with
          | inl j =>
            have hfi : f i = j.1 := by simp [f, h1, hvs]
            rw [hfi]
            have ha_j : a j.1 = v j := by simp [a, j.2]
            have h0 := ha0_in i h1
            rw [hvs] at h0
            exact ha_j.trans h0.symm
          | inr b =>
            have hfi : f i = k + bs.idxOf b := by simp [f, h1, hvs]
            rw [hfi]
            have hmem : b ∈ bs := by
              simp only [bs, List.mem_dedup, List.mem_filterMap]
              exact ⟨vs[i], List.getElem_mem h1, by simp [hvs]⟩
            have hidx : bs.idxOf b < bs.length := List.idxOf_lt_length_of_mem hmem
            have hnk : ¬ (k + bs.idxOf b < k) := by omega
            have hkb : k + bs.idxOf b < k + bs.length := by omega
            have ha_b : a (k + bs.idxOf b) = t b := by
              dsimp only [a]
              simp only [hnk, hkb, ↓reduceDIte]
              have hget : bs[k + bs.idxOf b - k]'(by omega) = b := by
                have : k + bs.idxOf b - k = bs.idxOf b := by omega
                simp [this, List.getElem_idxOf]
              rw [hget]
            have h0 := ha0_in i h1
            rw [hvs] at h0
            exact ha_b.trans h0.symm
        · have hfi : f i = k + bs.length + (i - vs.length) := by simp [f, h1]
          rw [hfi]
          have hnk : ¬ (k + bs.length + (i - vs.length) < k) := by omega
          have hnb : ¬ (k + bs.length + (i - vs.length) < k + bs.length) := by omega
          dsimp only [a]
          simp only [hnk, hnb, ↓reduceDIte]
          congr 1; omega
      refine ⟨a, fun j => by simp [a, j.2], ?_⟩
      intro eq heq
      simp only [eqs, List.mem_append, List.mem_map, List.mem_singleton] at heq
      rcases heq with ⟨e, he, rfl⟩ | rfl
      · rw [NatEq.holds_remap]
        exact (NatEq.holds_congr fun i hi => haf i (lt_of_lt_of_le hi (hbd0 e he))).mpr
          (ha0_eq e he)
      · simp only [NatEq.holds_copy, haf pOut hpOut, haf nOut hnOut]
        change p (Sum.elim v t) = 0 at ht
        rw [ht] at ha0_val
        omega
    · rintro ⟨a, ha_in, ha_eq⟩
      let t : β → ℕ := fun b => if b ∈ bs then a (k + bs.idxOf b) else 0
      refine ⟨t, ?_⟩
      have hval : (a (f pOut) : ℤ) - (a (f nOut) : ℤ) = p (Sum.elim v t) := by
        apply (hspec0 (Sum.elim v t)).2 (a ∘ f)
        · intro i hi
          simp only [Function.comp_apply, f, hi, ↓reduceDIte]
          cases hvs : vs[i] with
          | inl j => exact ha_in j
          | inr b =>
            have hmem : b ∈ bs := by
              simp only [bs, List.mem_dedup, List.mem_filterMap]
              exact ⟨vs[i], List.getElem_mem hi, by simp [hvs]⟩
            simp [t, hmem]
        · intro e he
          exact (NatEq.holds_remap f a e).mp
            (ha_eq (e.remap f) (List.mem_append_left _ (List.mem_map_of_mem he)))
      have hcopy : a (f pOut) = a (f nOut) := ha_eq (.copy (f pOut) (f nOut)) (by simp [eqs])
      rw [hcopy, sub_self] at hval
      exact hval.symm

/-! ### Exponentiation Relation `PowRel` -/

/-- `PowRel v` holds iff `v 2 = v 0 ^ v 1`. -/
def PowRel : Set (Fin 3 → ℕ) :=
  {v | v 2 = v 0 ^ v 1}

private theorem dioph_powRel : Dioph PowRel :=
  Dioph.eq_dioph (Dioph.proj_dioph (2 : Fin 3))
    (Dioph.pow_dioph (Dioph.proj_dioph (0 : Fin 3)) (Dioph.proj_dioph (1 : Fin 3)))

/-- Fixed constant auxiliary wire count for `powCircuit`. -/
noncomputable def powAuxCount : ℕ :=
  (dioph_exists_natEqs dioph_powRel).choose

/-- Fixed constant `NatEq` circuit verifying `a 2 = a 0 ^ a 1`. -/
noncomputable def powCircuit : List NatEq :=
  (dioph_exists_natEqs dioph_powRel).choose_spec.choose

theorem powCircuit_bound : ∀ eq ∈ powCircuit, eq.bound ≤ 3 + powAuxCount :=
  (dioph_exists_natEqs dioph_powRel).choose_spec.choose_spec.1

theorem powCircuit_spec (x y z : ℕ) :
    z = x ^ y ↔
      ∃ a : ℕ → ℕ, a 0 = x ∧ a 1 = y ∧ a 2 = z ∧ ∀ eq ∈ powCircuit, eq.holds a := by
  let v : Fin 3 → ℕ := ![x, y, z]
  have h := (dioph_exists_natEqs dioph_powRel).choose_spec.choose_spec.2 v
  have hv : v ∈ PowRel ↔ z = x ^ y := Iff.rfl
  rw [← hv, h]
  constructor
  · rintro ⟨a, ha, heq⟩
    exact ⟨a, ha 0, ha 1, ha 2, heq⟩
  · rintro ⟨a, h0, h1, h2, heq⟩
    refine ⟨a, fun j => ?_, heq⟩
    fin_cases j <;> simp [v, h0, h1, h2]

/-! ### Bitwise Inclusion Relation `MaskRel` via Lucas Mod 2 -/

/-- Bitwise inclusion `a ⪯ b`: every 1-bit of `a` is also a 1-bit of `b`. -/
def MaskRel (a b : ℕ) : Prop :=
  ∀ j : ℕ, a.testBit j = true → b.testBit j = true

theorem maskRel_iff (a b : ℕ) :
    MaskRel a b ↔ ∀ j : ℕ, a.testBit j = true → b.testBit j = true := by
  rfl

private theorem maskRel_iff_choose_mod_two (a b : ℕ) :
    MaskRel a b ↔ b.choose a % 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N := max a b + 1
  have haN : a < 2 ^ N := lt_of_le_of_lt (by omega : a ≤ N) Nat.lt_two_pow_self
  have hbN : b < 2 ^ N := lt_of_le_of_lt (by omega : b ≤ N) Nat.lt_two_pow_self
  have hlucas : b.choose a % 2 =
      (∏ i ∈ Finset.range N, (b / 2 ^ i % 2).choose (a / 2 ^ i % 2)) % 2 :=
    Choose.choose_modEq_prod_range_choose_nat hbN haN
  have hfac_le : ∀ i, (b / 2 ^ i % 2).choose (a / 2 ^ i % 2) = 0 ∨
      (b / 2 ^ i % 2).choose (a / 2 ^ i % 2) = 1 := fun i => by
    have hb2 : b / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have ha2 : a / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by norm_num)
    interval_cases (b / 2 ^ i % 2) <;> interval_cases (a / 2 ^ i % 2) <;> simp
  have hfac_eq_one : ∀ i, (b / 2 ^ i % 2).choose (a / 2 ^ i % 2) = 1 ↔
      (a.testBit i = true → b.testBit i = true) := fun i => by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_eq]
    have hb2 : b / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have ha2 : a / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by norm_num)
    interval_cases (b / 2 ^ i % 2) <;> interval_cases (a / 2 ^ i % 2) <;> simp
  have hprod_01 : ∀ s : Finset ℕ,
      (∏ i ∈ s, (b / 2 ^ i % 2).choose (a / 2 ^ i % 2)) = 0 ∨
      (∏ i ∈ s, (b / 2 ^ i % 2).choose (a / 2 ^ i % 2)) = 1 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => right; simp
    | cons x s hx ih =>
      rw [Finset.prod_cons]
      rcases hfac_le x with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]
  have hprod_eq_one : (∏ i ∈ Finset.range N, (b / 2 ^ i % 2).choose (a / 2 ^ i % 2)) = 1 ↔
      ∀ i < N, (b / 2 ^ i % 2).choose (a / 2 ^ i % 2) = 1 := by
    constructor
    · intro h i hi
      rcases hfac_le i with h0 | h1
      · have hzero : (∏ j ∈ Finset.range N, (b / 2 ^ j % 2).choose (a / 2 ^ j % 2)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_range.mpr hi) h0
        omega
      · exact h1
    · intro h
      exact Finset.prod_eq_one fun i hi => h i (Finset.mem_range.mp hi)
  rw [hlucas]
  have hmod1 : (∏ i ∈ Finset.range N, (b / 2 ^ i % 2).choose (a / 2 ^ i % 2)) % 2 = 1 ↔
      (∏ i ∈ Finset.range N, (b / 2 ^ i % 2).choose (a / 2 ^ i % 2)) = 1 := by
    rcases hprod_01 (Finset.range N) with h | h <;> simp [h]
  rw [hmod1, hprod_eq_one]
  constructor
  · intro h i _
    exact (hfac_eq_one i).mpr (h i)
  · intro h i hi
    by_cases hiN : i < N
    · exact (hfac_eq_one i).mp (h i hiN) hi
    · have hlt : a < 2 ^ i := lt_of_lt_of_le haN (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow hlt] at hi
      simp at hi

private theorem choose_eq_div_mod_pow {a b : ℕ} (hab : a ≤ b) :
    b.choose a = ((2 ^ b + 2) ^ b / (2 ^ b + 1) ^ a) % (2 ^ b + 1) := by
  set B := 2 ^ b + 1 with hB_def
  have hB_pos : 0 < B := Nat.succ_pos _
  have hBa_pos : 0 < B ^ a := pow_pos hB_pos a
  have hsum_choose : ∑ k ∈ Finset.range (b + 1), b.choose k = 2 ^ b := Nat.sum_range_choose b
  have hbin : (B + 1) ^ b = ∑ k ∈ Finset.range (b + 1), b.choose k * B ^ k := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ => by simp only [one_pow, mul_one, Nat.cast_id]; ring
  have hsplit1 : ∑ k ∈ Finset.range (b + 1), b.choose k * B ^ k =
      (∑ k ∈ Finset.range a, b.choose k * B ^ k) +
      b.choose a * B ^ a +
      ∑ k ∈ Finset.Ico (a + 1) (b + 1), b.choose k * B ^ k := by
    rw [← Finset.sum_range_add_sum_Ico (f := fun k => b.choose k * B ^ k)
      (by omega : a + 1 ≤ b + 1), Finset.sum_range_succ]
  let L := ∑ k ∈ Finset.range a, b.choose k * B ^ k
  have hL_lt : L < B ^ a := by
    cases a with
    | zero => simp [L]
    | succ a' =>
      have hterm : ∀ k ∈ Finset.range (a' + 1), b.choose k * B ^ k ≤ b.choose k * B ^ a' := by
        intro k hk
        have hk' : k ≤ a' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB_pos hk')
      have hsub : Finset.range (a' + 1) ⊆ Finset.range (b + 1) :=
        Finset.range_mono (by omega)
      calc L ≤ ∑ k ∈ Finset.range (a' + 1), b.choose k * B ^ a' := Finset.sum_le_sum hterm
        _ = (∑ k ∈ Finset.range (a' + 1), b.choose k) * B ^ a' := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ k ∈ Finset.range (b + 1), b.choose k) * B ^ a' :=
            Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset hsub)
        _ = 2 ^ b * B ^ a' := by rw [hsum_choose]
        _ < B * B ^ a' := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hB_pos a')
        _ = B ^ (a' + 1) := by rw [pow_succ']
  let Q := ∑ k ∈ Finset.Ico (a + 1) (b + 1), b.choose k * B ^ (k - (a + 1))
  have hH_eq : ∑ k ∈ Finset.Ico (a + 1) (b + 1), b.choose k * B ^ k = B ^ a * (B * Q) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : a + 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hpow : B ^ k = B ^ a * (B * B ^ (k - (a + 1))) := by
      calc B ^ k = B ^ (a + (1 + (k - (a + 1)))) := by congr 1; omega
        _ = B ^ a * (B * B ^ (k - (a + 1))) := by rw [pow_add, pow_add, pow_one]
    rw [hpow]; ring
  have hchoose_lt : b.choose a < B := by
    have hle : b.choose a ≤ ∑ k ∈ Finset.range (b + 1), b.choose k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    omega
  have htot : (2 ^ b + 2) ^ b = L + B ^ a * (b.choose a + B * Q) := by
    have h2 : 2 ^ b + 2 = B + 1 := by omega
    rw [h2, hbin, hsplit1, hH_eq]
    ring
  rw [htot, Nat.add_mul_div_left _ _ hBa_pos, Nat.div_eq_of_lt hL_lt, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hchoose_lt]

private theorem maskRel_iff_dioph_formula (a b : ℕ) :
    MaskRel a b ↔ a ≤ b ∧ (((2 ^ b + 2) ^ b / (2 ^ b + 1) ^ a) % (2 ^ b + 1)) % 2 = 1 := by
  rw [maskRel_iff_choose_mod_two]
  constructor
  · intro h
    have hab : a ≤ b := by
      by_contra hlt
      rw [Nat.choose_eq_zero_of_lt (not_le.mp hlt)] at h
      simp at h
    exact ⟨hab, by rw [← choose_eq_div_mod_pow hab]; exact h⟩
  · rintro ⟨hab, h⟩
    rw [choose_eq_div_mod_pow hab]
    exact h

private theorem dioph_maskRel : Dioph {v : Fin 2 → ℕ | MaskRel (v 0) (v 1)} := by
  have hle : Dioph {v : Fin 2 → ℕ | v 0 ≤ v 1} :=
    Dioph.le_dioph (Dioph.proj_dioph (0 : Fin 2)) (Dioph.proj_dioph (1 : Fin 2))
  have h2b : Dioph.DiophFn fun v : Fin 2 → ℕ => 2 ^ v 1 :=
    Dioph.pow_dioph (Dioph.const_dioph 2) (Dioph.proj_dioph (1 : Fin 2))
  have hB : Dioph.DiophFn fun v : Fin 2 → ℕ => 2 ^ v 1 + 1 :=
    Dioph.add_dioph h2b (Dioph.const_dioph 1)
  have hB1 : Dioph.DiophFn fun v : Fin 2 → ℕ => 2 ^ v 1 + 2 :=
    Dioph.add_dioph h2b (Dioph.const_dioph 2)
  have hnum : Dioph.DiophFn fun v : Fin 2 → ℕ => (2 ^ v 1 + 2) ^ v 1 :=
    Dioph.pow_dioph hB1 (Dioph.proj_dioph (1 : Fin 2))
  have hden : Dioph.DiophFn fun v : Fin 2 → ℕ => (2 ^ v 1 + 1) ^ v 0 :=
    Dioph.pow_dioph hB (Dioph.proj_dioph (0 : Fin 2))
  have hquot : Dioph.DiophFn fun v : Fin 2 → ℕ => (2 ^ v 1 + 2) ^ v 1 / (2 ^ v 1 + 1) ^ v 0 :=
    Dioph.div_dioph hnum hden
  have hch : Dioph.DiophFn fun v : Fin 2 → ℕ =>
      ((2 ^ v 1 + 2) ^ v 1 / (2 ^ v 1 + 1) ^ v 0) % (2 ^ v 1 + 1) :=
    Dioph.mod_dioph hquot hB
  have hmod2 : Dioph.DiophFn fun v : Fin 2 → ℕ =>
      (((2 ^ v 1 + 2) ^ v 1 / (2 ^ v 1 + 1) ^ v 0) % (2 ^ v 1 + 1)) % 2 :=
    Dioph.mod_dioph hch (Dioph.const_dioph 2)
  have heq : Dioph {v : Fin 2 → ℕ |
      (((2 ^ v 1 + 2) ^ v 1 / (2 ^ v 1 + 1) ^ v 0) % (2 ^ v 1 + 1)) % 2 = 1} :=
    Dioph.eq_dioph hmod2 (Dioph.const_dioph 1)
  exact Dioph.ext (Dioph.inter hle heq) fun v => (maskRel_iff_dioph_formula (v 0) (v 1)).symm

/-- Fixed constant auxiliary wire count for `maskCircuit`. -/
noncomputable def maskAuxCount : ℕ :=
  (dioph_exists_natEqs dioph_maskRel).choose

/-- Fixed constant `NatEq` circuit verifying `MaskRel (a 0) (a 1)`. -/
noncomputable def maskCircuit : List NatEq :=
  (dioph_exists_natEqs dioph_maskRel).choose_spec.choose

theorem maskCircuit_bound : ∀ eq ∈ maskCircuit, eq.bound ≤ 2 + maskAuxCount :=
  (dioph_exists_natEqs dioph_maskRel).choose_spec.choose_spec.1

theorem maskCircuit_spec (x y : ℕ) :
    MaskRel x y ↔ ∃ a : ℕ → ℕ, a 0 = x ∧ a 1 = y ∧ ∀ eq ∈ maskCircuit, eq.holds a := by
  let v : Fin 2 → ℕ := ![x, y]
  have h := (dioph_exists_natEqs dioph_maskRel).choose_spec.choose_spec.2 v
  have hv : v ∈ {u : Fin 2 → ℕ | MaskRel (u 0) (u 1)} ↔ MaskRel x y := Iff.rfl
  rw [← hv, h]
  constructor
  · rintro ⟨a, ha, heq⟩
    exact ⟨a, ha 0, ha 1, heq⟩
  · rintro ⟨a, h0, h1, heq⟩
    refine ⟨a, fun j => ?_, heq⟩
    fin_cases j <;> simp [v, h0, h1]

end DiophToNatEq

end Papers.arxiv_2301_03708
