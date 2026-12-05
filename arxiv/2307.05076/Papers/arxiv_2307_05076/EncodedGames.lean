module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hyland, Julian Gutierrez, Michael
   Wooldridge, "Incentive Engineering for Concurrent Games", arXiv:2307.05076,
   https://arxiv.org/abs/2307.05076, DOI: https://doi.org/10.4204/EPTCS.379.28. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05076.Defs
public import Papers.arxiv_2307_05076.TwoExpTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete Encoded Concurrent Games and Polynomial-Time Decision-Problem Reductions

Defines concrete finite rational-cost concurrent games (`FinGame`) together with canonical binary
encodings `encLTLNat : LTL ℕ ↪ List Bool`, `encFinGame : FinGame ↪ List Bool`, and
`encFinGameGoal : FinGame × LTL ℕ ↪ List Bool`. Formalizes the decision problems of the paper
(`NEExistenceProblem`, `ENashProblem`, `ENashImplProblem`, `StaticENashImplProblem`,
`ANashImplProblem`) and proves the polynomial-time many-one reductions linking them
(`main.tex:343-346, 391-406, 418-420, 506`).

## Main definitions

* `Papers.arxiv_2307_05076.FinGame`: concrete finite concurrent game with explicit transition,
  labelling, and rational-cost tables and finite LTL goals.
* `Papers.arxiv_2307_05076.encLTLNat`, `Papers.arxiv_2307_05076.encFinGame`,
  `Papers.arxiv_2307_05076.encFinGameGoal`: canonical binary encodings into `List Bool`.
* `Papers.arxiv_2307_05076.NEExistenceProblem`, `Papers.arxiv_2307_05076.ENashProblem`,
  `Papers.arxiv_2307_05076.ENashImplProblem`,
  `Papers.arxiv_2307_05076.StaticENashImplProblem`,
  `Papers.arxiv_2307_05076.ANashImplProblem`: the computational decision problems.

## Main results

* `Papers.arxiv_2307_05076.eNashImpl_eq_eNash`,
  `Papers.arxiv_2307_05076.staticENashImpl_eq_eNash`: exact coincidence of E-Nash
  implementation (dynamic or static) with `E-Nash` on `𝒢⁰` (`main.tex:403-405`).
* `Papers.arxiv_2307_05076.polyTimeReducible_neExistence_eNash`,
  `Papers.arxiv_2307_05076.polyTimeReducible_neExistence_eNashImpl`,
  `Papers.arxiv_2307_05076.polyTimeReducible_neExistence_staticENashImpl`,
  `Papers.arxiv_2307_05076.polyTimeReducible_neExistence_aNashImpl`: polynomial-time reductions
  from `NE(𝒢⁰) ≠ ∅` via `𝒢 ↦ (𝒢⁰, ⊤)` (`main.tex:403, 506`).
-/

namespace Papers.arxiv_2307_05076

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### Functorial renaming on LTL formulas and preorder token encoding -/

/-- Map atomic propositions along `f : Φ → Ψ` inside an LTL formula. -/
def LTL.map {Φ Ψ : Type*} (f : Φ → Ψ) : LTL Φ → LTL Ψ
  | .top => .top
  | .var p => .var (f p)
  | .neg φ => .neg (φ.map f)
  | .or φ ψ => .or (φ.map f) (ψ.map f)
  | .next φ => .next (φ.map f)
  | .unt φ ψ => .unt (φ.map f) (ψ.map f)

@[simp]
theorem LTL.map_top {Φ Ψ : Type*} (f : Φ → Ψ) : (LTL.top : LTL Φ).map f = .top := by rfl

@[simp]
theorem LTL.map_var {Φ Ψ : Type*} (f : Φ → Ψ) (p : Φ) : (LTL.var p).map f = .var (f p) := by rfl

@[simp]
theorem LTL.map_neg {Φ Ψ : Type*} (f : Φ → Ψ) (φ : LTL Φ) :
    (LTL.neg φ).map f = .neg (φ.map f) := by rfl

@[simp]
theorem LTL.map_or {Φ Ψ : Type*} (f : Φ → Ψ) (φ ψ : LTL Φ) :
    (LTL.or φ ψ).map f = .or (φ.map f) (ψ.map f) := by rfl

@[simp]
theorem LTL.map_next {Φ Ψ : Type*} (f : Φ → Ψ) (φ : LTL Φ) :
    (LTL.next φ).map f = .next (φ.map f) := by rfl

@[simp]
theorem LTL.map_unt {Φ Ψ : Type*} (f : Φ → Ψ) (φ ψ : LTL Φ) :
    (LTL.unt φ ψ).map f = .unt (φ.map f) (ψ.map f) := by rfl

theorem LTL.sat_map {Φ Ψ : Type*} (f : Φ → Ψ) (w : ℕ → Set Ψ) (t : ℕ) (φ : LTL Φ) :
    LTL.Sat w t (φ.map f) ↔ LTL.Sat (fun k => f ⁻¹' w k) t φ := by
  induction φ generalizing t with
  | top => simp [LTL.map]
  | var p => simp [LTL.map]
  | neg φ ih => simp [LTL.map, ih]
  | or φ ψ ih₁ ih₂ => simp [LTL.map, ih₁, ih₂]
  | next φ ih => simp [LTL.map, ih]
  | unt φ ψ ih₁ ih₂ =>
    simp only [LTL.map, LTL.sat_unt_iff]
    constructor
    · rintro ⟨j, hj, hψ, hφ⟩
      exact ⟨j, hj, (ih₂ j).mp hψ, fun k hk1 hk2 => (ih₁ k).mp (hφ k hk1 hk2)⟩
    · rintro ⟨j, hj, hψ, hφ⟩
      exact ⟨j, hj, (ih₂ j).mpr hψ, fun k hk1 hk2 => (ih₁ k).mpr (hφ k hk1 hk2)⟩

/-- Number of AST nodes in an LTL formula. -/
def LTL.size {Φ : Type*} : LTL Φ → ℕ
  | .top => 1
  | .var _ => 1
  | .neg φ => 1 + φ.size
  | .or φ ψ => 1 + φ.size + ψ.size
  | .next φ => 1 + φ.size
  | .unt φ ψ => 1 + φ.size + ψ.size

@[simp] theorem LTL.size_top {Φ : Type*} : (LTL.top : LTL Φ).size = 1 := by rfl
@[simp] theorem LTL.size_var {Φ : Type*} (p : Φ) : (LTL.var p).size = 1 := by rfl
@[simp] theorem LTL.size_neg {Φ : Type*} (φ : LTL Φ) :
    (LTL.neg φ).size = 1 + φ.size := by rfl
@[simp] theorem LTL.size_or {Φ : Type*} (φ ψ : LTL Φ) :
    (LTL.or φ ψ).size = 1 + φ.size + ψ.size := by rfl
@[simp] theorem LTL.size_next {Φ : Type*} (φ : LTL Φ) :
    (LTL.next φ).size = 1 + φ.size := by rfl
@[simp] theorem LTL.size_unt {Φ : Type*} (φ ψ : LTL Φ) :
    (LTL.unt φ ψ).size = 1 + φ.size + ψ.size := by rfl

/-- Preorder token serialization of `LTL ℕ`: `(tag, payload)` where tags `0..5` stand for
`top, var, neg, or, next, unt`. -/
def ltlToTokens : LTL ℕ → List (ℕ × ℕ)
  | .top => [(0, 0)]
  | .var p => [(1, p)]
  | .neg φ => (2, 0) :: ltlToTokens φ
  | .or φ ψ => (3, 0) :: ltlToTokens φ ++ ltlToTokens ψ
  | .next φ => (4, 0) :: ltlToTokens φ
  | .unt φ ψ => (5, 0) :: ltlToTokens φ ++ ltlToTokens ψ

@[simp] theorem ltlToTokens_top : ltlToTokens .top = [(0, 0)] := by rfl
@[simp] theorem ltlToTokens_var (p : ℕ) : ltlToTokens (.var p) = [(1, p)] := by rfl
@[simp] theorem ltlToTokens_neg (φ : LTL ℕ) :
    ltlToTokens (.neg φ) = (2, 0) :: ltlToTokens φ := by rfl
@[simp] theorem ltlToTokens_or (φ ψ : LTL ℕ) :
    ltlToTokens (.or φ ψ) = (3, 0) :: ltlToTokens φ ++ ltlToTokens ψ := by rfl
@[simp] theorem ltlToTokens_next (φ : LTL ℕ) :
    ltlToTokens (.next φ) = (4, 0) :: ltlToTokens φ := by rfl
@[simp] theorem ltlToTokens_unt (φ ψ : LTL ℕ) :
    ltlToTokens (.unt φ ψ) = (5, 0) :: ltlToTokens φ ++ ltlToTokens ψ := by rfl

theorem ltlToTokens_length (φ : LTL ℕ) : (ltlToTokens φ).length = φ.size := by
  induction φ with
  | top => rfl
  | var _ => rfl
  | neg φ ih => simp [ltlToTokens, LTL.size, ih, Nat.add_comm]
  | or φ ψ ih₁ ih₂ => simp [ltlToTokens, LTL.size, ih₁, ih₂]; omega
  | next φ ih => simp [ltlToTokens, LTL.size, ih, Nat.add_comm]
  | unt φ ψ ih₁ ih₂ => simp [ltlToTokens, LTL.size, ih₁, ih₂]; omega

/-- Prefix-free uniqueness of `ltlToTokens`: if `ltlToTokens φ₁ ++ r₁ = ltlToTokens φ₂ ++ r₂`,
then `φ₁ = φ₂` and `r₁ = r₂`. -/
theorem ltlToTokens_prefix_inj :
    ∀ (φ₁ φ₂ : LTL ℕ) (r₁ r₂ : List (ℕ × ℕ)),
      ltlToTokens φ₁ ++ r₁ = ltlToTokens φ₂ ++ r₂ → φ₁ = φ₂ ∧ r₁ = r₂ := by
  intro φ₁
  induction φ₁ with
  | top =>
    intro φ₂ r₁ r₂ h
    cases φ₂ with
    | top =>
      simp only [ltlToTokens, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      exact ⟨rfl, h⟩
    | _ => simp [ltlToTokens] at h
  | var p =>
    intro φ₂ r₁ r₂ h
    cases φ₂ with
    | var q =>
      simp only [ltlToTokens, List.cons_append, List.nil_append, List.cons.injEq,
        Prod.mk.injEq, true_and] at h
      exact ⟨congrArg LTL.var h.1, h.2⟩
    | _ => simp [ltlToTokens] at h
  | neg φ ih =>
    intro φ₂ r₁ r₂ h
    cases φ₂ with
    | neg φ' =>
      simp only [ltlToTokens, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hφ, hr⟩ := ih φ' r₁ r₂ h
      exact ⟨congrArg LTL.neg hφ, hr⟩
    | _ => simp [ltlToTokens] at h
  | or φ ψ ih₁ ih₂ =>
    intro φ₂ r₁ r₂ h
    cases φ₂ with
    | or φ' ψ' =>
      simp only [ltlToTokens, List.cons_append, List.append_assoc, List.cons.injEq,
        true_and] at h
      obtain ⟨hφ, hmid⟩ := ih₁ φ' (ltlToTokens ψ ++ r₁) (ltlToTokens ψ' ++ r₂) h
      obtain ⟨hψ, hr⟩ := ih₂ ψ' r₁ r₂ hmid
      exact ⟨by rw [hφ, hψ], hr⟩
    | _ => simp [ltlToTokens] at h
  | next φ ih =>
    intro φ₂ r₁ r₂ h
    cases φ₂ with
    | next φ' =>
      simp only [ltlToTokens, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hφ, hr⟩ := ih φ' r₁ r₂ h
      exact ⟨congrArg LTL.next hφ, hr⟩
    | _ => simp [ltlToTokens] at h
  | unt φ ψ ih₁ ih₂ =>
    intro φ₂ r₁ r₂ h
    cases φ₂ with
    | unt φ' ψ' =>
      simp only [ltlToTokens, List.cons_append, List.append_assoc, List.cons.injEq,
        true_and] at h
      obtain ⟨hφ, hmid⟩ := ih₁ φ' (ltlToTokens ψ ++ r₁) (ltlToTokens ψ' ++ r₂) h
      obtain ⟨hψ, hr⟩ := ih₂ ψ' r₁ r₂ hmid
      exact ⟨by rw [hφ, hψ], hr⟩
    | _ => simp [ltlToTokens] at h

theorem ltlToTokens_injective : Function.Injective ltlToTokens := by
  intro φ₁ φ₂ h
  exact (ltlToTokens_prefix_inj φ₁ φ₂ [] [] (by simpa using h)).1

/-- Canonical binary encoding of `LTL ℕ` formulas via preorder tokens `(tag, payload)`. -/
def encLTLNat : LTL ℕ ↪ List Bool :=
  Function.Embedding.trans ⟨ltlToTokens, ltlToTokens_injective⟩
    (encList (encPair encUnary encUnary))

theorem encLTLNat_apply (φ : LTL ℕ) :
    encLTLNat φ = encList (encPair encUnary encUnary) (ltlToTokens φ) := by
  unfold encLTLNat; rfl

theorem computableInPolyTime_ltlToTokens :
    ComputableInPolyTime ltlToTokens encLTLNat (encList (encPair encUnary encUnary)) :=
  ComputableInPolyTime.of_eq fun φ => (encLTLNat_apply φ).symm

theorem computableInPolyTime_ltlOfTokens {α : Type} {encIn : α ↪ List Bool} {f : α → LTL ℕ}
    (hf : ComputableInPolyTime (fun a => ltlToTokens (f a)) encIn
      (encList (encPair encUnary encUnary))) :
    ComputableInPolyTime f encIn encLTLNat := by
  obtain ⟨t, s, ht, hs, k, State, hfin, tm, htm⟩ := hf
  refine ⟨t, s, ht, hs, k, State, hfin, tm, fun a => ?_⟩
  have ha := htm a
  rwa [← encLTLNat_apply (f a)] at ha

/-! ### Mixed-Radix Action-Profile Indexing -/

/-- Total number of action profiles `∏_i (actionCounts[i] + 1)`. -/
def profileCount : List ℕ → ℕ
  | [] => 1
  | a :: rest => (a + 1) * profileCount rest

theorem profileCount_pos (cs : List ℕ) : 0 < profileCount cs := by
  induction cs with
  | nil => exact Nat.one_pos
  | cons a rest ih => exact Nat.mul_pos (Nat.succ_pos a) ih

@[simp]
theorem profileCount_nil : profileCount [] = 1 := by rfl

@[simp]
theorem profileCount_cons (a : ℕ) (rest : List ℕ) :
    profileCount (a :: rest) = (a + 1) * profileCount rest := by rfl

/-- Mixed-radix index of an action profile `α : ∀ i : Fin cs.length, Fin (cs[i] + 1)`. -/
def encodeProfile : (cs : List ℕ) → (∀ i : Fin cs.length, Fin (cs[i] + 1)) → ℕ
  | [], _ => 0
  | a :: rest, α => (α 0).val + (a + 1) * encodeProfile rest (fun i => α i.succ)

@[simp]
theorem encodeProfile_nil (α : ∀ i : Fin ([] : List ℕ).length, Fin (([] : List ℕ)[i] + 1)) :
    encodeProfile [] α = 0 := by rfl

@[simp]
theorem encodeProfile_cons (a : ℕ) (rest : List ℕ)
    (α : ∀ i : Fin (a :: rest).length, Fin ((a :: rest)[i] + 1)) :
    encodeProfile (a :: rest) α = (α 0).val + (a + 1) * encodeProfile rest (fun i => α i.succ) := by
  rfl

theorem encodeProfile_lt (cs : List ℕ) (α : ∀ i : Fin cs.length, Fin (cs[i] + 1)) :
    encodeProfile cs α < profileCount cs := by
  induction cs with
  | nil => simp [encodeProfile, profileCount]
  | cons a rest ih =>
    unfold encodeProfile profileCount
    have h0 : (α 0).val < a + 1 := (α 0).isLt
    have h1 := ih (fun i => α i.succ)
    have hle : encodeProfile rest (fun i => α i.succ) + 1 ≤ profileCount rest := h1
    calc (α 0).val + (a + 1) * encodeProfile rest (fun i => α i.succ)
        < (a + 1) + (a + 1) * encodeProfile rest (fun i => α i.succ) := by omega
      _ = (a + 1) * (encodeProfile rest (fun i => α i.succ) + 1) := by ring
      _ ≤ (a + 1) * profileCount rest := Nat.mul_le_mul_left (a + 1) hle

/-- Decode a mixed-radix index `idx` back to an action profile. -/
def decodeProfile : (cs : List ℕ) → ℕ → ∀ i : Fin cs.length, Fin (cs[i] + 1)
  | [], _ => fun i => Fin.elim0 i
  | a :: rest, idx => fun i =>
    Fin.cases ⟨idx % (a + 1), Nat.mod_lt _ (Nat.succ_pos a)⟩
      (fun j => decodeProfile rest (idx / (a + 1)) j) i

theorem decodeProfile_encodeProfile (cs : List ℕ)
    (α : ∀ i : Fin cs.length, Fin (cs[i] + 1)) :
    decodeProfile cs (encodeProfile cs α) = α := by
  induction cs with
  | nil => funext i; exact Fin.elim0 i
  | cons a rest ih =>
    funext i
    refine Fin.cases ?_ ?_ i
    · unfold decodeProfile encodeProfile
      simp only [Fin.cases_zero]
      apply Fin.ext
      dsimp only
      have hlt : (α 0).val < a + 1 := (α 0).isLt
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    · intro j
      unfold decodeProfile encodeProfile
      simp only [Fin.cases_succ]
      have h0lt : (α 0).val < a + 1 := (α 0).isLt
      have hdiv : ((α 0).val + (a + 1) * encodeProfile rest (fun k => α k.succ)) / (a + 1) =
          encodeProfile rest (fun k => α k.succ) := by
        rw [Nat.add_mul_div_left _ _ (Nat.succ_pos a), Nat.div_eq_of_lt h0lt, Nat.zero_add]
      rw [hdiv]
      exact congrFun (ih (fun k => α k.succ)) j

theorem encodeProfile_decodeProfile (cs : List ℕ) {idx : ℕ} (h : idx < profileCount cs) :
    encodeProfile cs (decodeProfile cs idx) = idx := by
  induction cs generalizing idx with
  | nil =>
    unfold profileCount at h
    unfold encodeProfile
    omega
  | cons a rest ih =>
    unfold profileCount at h
    unfold encodeProfile decodeProfile
    simp only [Fin.cases_zero, Fin.cases_succ]
    have hdiv_lt : idx / (a + 1) < profileCount rest :=
      Nat.div_lt_of_lt_mul h
    rw [ih hdiv_lt]
    have hdm := Nat.mod_add_div idx (a + 1)
    omega

/-- Extract agent `i`'s action coordinate from mixed-radix profile index `idx`. -/
def actionOfIdx : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | a :: _, idx, 0 => idx % (a + 1)
  | a :: rest, idx, i + 1 => actionOfIdx rest (idx / (a + 1)) i

theorem actionOfIdx_eq_decodeProfile (cs : List ℕ) (idx : ℕ) (i : Fin cs.length) :
    actionOfIdx cs idx i.val = (decodeProfile cs idx i).val := by
  induction cs generalizing idx with
  | nil => exact Fin.elim0 i
  | cons a rest ih =>
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      exact ih (idx / (a + 1)) j

/-- Replace agent `i`'s coordinate in mixed-radix profile index `idx` with action `v`. -/
def setActionIdx : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], idx, _, _ => idx
  | a :: _, idx, 0, v => v % (a + 1) + (a + 1) * (idx / (a + 1))
  | a :: rest, idx, i + 1, v =>
    idx % (a + 1) + (a + 1) * setActionIdx rest (idx / (a + 1)) i v

@[simp]
theorem setActionIdx_nil (idx i v : ℕ) : setActionIdx [] idx i v = idx := by rfl

@[simp]
theorem setActionIdx_zero (a : ℕ) (rest : List ℕ) (idx v : ℕ) :
    setActionIdx (a :: rest) idx 0 v = v % (a + 1) + (a + 1) * (idx / (a + 1)) := by rfl

@[simp]
theorem setActionIdx_succ (a : ℕ) (rest : List ℕ) (idx i v : ℕ) :
    setActionIdx (a :: rest) idx (i + 1) v =
      idx % (a + 1) + (a + 1) * setActionIdx rest (idx / (a + 1)) i v := by rfl

theorem setActionIdx_lt (cs : List ℕ) {idx : ℕ} (h : idx < profileCount cs) (i v : ℕ) :
    setActionIdx cs idx i v < profileCount cs := by
  induction cs generalizing idx i with
  | nil => exact h
  | cons a rest ih =>
    unfold profileCount at h ⊢
    cases i with
    | zero =>
      unfold setActionIdx
      have hmod : v % (a + 1) < a + 1 := Nat.mod_lt _ (Nat.succ_pos a)
      have hdiv : idx / (a + 1) < profileCount rest := Nat.div_lt_of_lt_mul h
      have hle : idx / (a + 1) + 1 ≤ profileCount rest := hdiv
      calc v % (a + 1) + (a + 1) * (idx / (a + 1))
          < (a + 1) + (a + 1) * (idx / (a + 1)) := by omega
        _ = (a + 1) * (idx / (a + 1) + 1) := by ring
        _ ≤ (a + 1) * profileCount rest := Nat.mul_le_mul_left (a + 1) hle
    | succ k =>
      unfold setActionIdx
      have hmod : idx % (a + 1) < a + 1 := Nat.mod_lt _ (Nat.succ_pos a)
      have hdiv : idx / (a + 1) < profileCount rest := Nat.div_lt_of_lt_mul h
      have hrec := ih hdiv k
      have hle : setActionIdx rest (idx / (a + 1)) k v + 1 ≤ profileCount rest := hrec
      calc idx % (a + 1) + (a + 1) * setActionIdx rest (idx / (a + 1)) k v
          < (a + 1) + (a + 1) * setActionIdx rest (idx / (a + 1)) k v := by omega
        _ = (a + 1) * (setActionIdx rest (idx / (a + 1)) k v + 1) := by ring
        _ ≤ (a + 1) * profileCount rest := Nat.mul_le_mul_left (a + 1) hle

theorem decodeProfile_setActionIdx (cs : List ℕ) (idx : ℕ) (i : Fin cs.length)
    (v : Fin (cs[i] + 1)) :
    decodeProfile cs (setActionIdx cs idx i.val v.val) =
      Function.update (decodeProfile cs idx) i v := by
  induction cs generalizing idx with
  | nil => exact Fin.elim0 i
  | cons a rest ih =>
    revert v
    refine Fin.cases ?_ ?_ i
    · intro v
      funext j
      refine Fin.cases ?_ ?_ j
      · simp only [Fin.val_zero, setActionIdx, decodeProfile, Fin.cases_zero, Function.update_self]
        apply Fin.ext
        dsimp only
        have hvlt : v.val < a + 1 := v.isLt
        rw [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.mod_eq_of_lt hvlt]
      · intro k
        simp only [Fin.val_zero, setActionIdx, decodeProfile, Fin.cases_succ,
          Function.update_of_ne (Fin.succ_ne_zero k)]
        have hdiv : (v.val % (a + 1) + (a + 1) * (idx / (a + 1))) / (a + 1) = idx / (a + 1) := by
          rw [Nat.add_mul_div_left _ _ (Nat.succ_pos a),
            Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.succ_pos a)), Nat.zero_add]
        rw [hdiv]
    · intro k v
      funext j
      refine Fin.cases ?_ ?_ j
      · simp only [Fin.val_succ, setActionIdx, decodeProfile, Fin.cases_zero,
          Function.update_of_ne (Fin.succ_ne_zero k).symm]
        apply Fin.ext
        dsimp only
        rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
      · intro l
        simp only [Fin.val_succ, setActionIdx, decodeProfile, Fin.cases_succ]
        have hdiv :
            (idx % (a + 1) + (a + 1) * setActionIdx rest (idx / (a + 1)) k.val v.val) / (a + 1) =
              setActionIdx rest (idx / (a + 1)) k.val v.val := by
          rw [Nat.add_mul_div_left _ _ (Nat.succ_pos a),
            Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.succ_pos a)), Nat.zero_add]
        rw [hdiv, ih (idx / (a + 1)) k v]
        by_cases hlk : l = k
        · subst hlk; simp
        · have hne : l.succ ≠ k.succ := fun h => hlk (Fin.succ_inj.mp h)
          rw [Function.update_of_ne hlk, Function.update_of_ne hne]
          rfl

/-! ### Concrete Finite Concurrent Games (`FinGame`) and Binary Encoding -/

/-- A concrete finite concurrent game with explicit transition, labelling, and non-negative
rational cost tables, and LTL goals over atomic proposition indices `ℕ`. -/
@[ext]
structure FinGame where
  /-- One less than the number of arena states (`|𝒮| = statesMinusOne + 1 ≥ 1`). -/
  statesMinusOne : ℕ
  /-- One less than the number of atomic propositions (`|Φ| = propsMinusOne + 1 ≥ 1`). -/
  propsMinusOne : ℕ
  /-- For each agent `i`, one less than `|Ac_i|` (`|Ac_i| = actionCounts[i] + 1 ≥ 1`). -/
  actionCounts : List ℕ
  /-- Transition table: row `s`, column `encodeProfile actionCounts α`, reduced mod `|𝒮|`. -/
  transTable : List (List ℕ)
  /-- Labelling table: proposition `p` holds at state `s` iff
  `(labelTable.getD s []).getD p false = true`. -/
  labelTable : List (List Bool)
  /-- Non-negative rational cost table indexed by `(s, α_idx, i)`: pair `(num, den)` denotes
  `(num : NNReal) / (den + 1 : NNReal)`. -/
  costTable : List (List (List (ℕ × ℕ)))
  /-- LTL goals for the agents (missing entries default to `LTL.top`). -/
  goals : List (LTL ℕ)

namespace FinGame

/-- Interpret an `LTL ℕ` formula in `G`'s finite vocabulary `Fin (G.propsMinusOne + 1)`. -/
def interpretLTL (G : FinGame) (φ : LTL ℕ) : LTL (Fin (G.propsMinusOne + 1)) :=
  φ.map fun p => ⟨p % (G.propsMinusOne + 1), Nat.mod_lt p (Nat.succ_pos _)⟩

@[simp]
theorem interpretLTL_top (G : FinGame) : G.interpretLTL .top = .top := by
  unfold interpretLTL; rfl

@[simp]
theorem interpretLTL_var (G : FinGame) (p : ℕ) :
    G.interpretLTL (.var p) = .var ⟨p % (G.propsMinusOne + 1), Nat.mod_lt p (Nat.succ_pos _)⟩ := by
  unfold interpretLTL; simp

@[simp]
theorem interpretLTL_neg (G : FinGame) (φ : LTL ℕ) :
    G.interpretLTL (.neg φ) = .neg (G.interpretLTL φ) := by
  unfold interpretLTL; simp

@[simp]
theorem interpretLTL_or (G : FinGame) (φ ψ : LTL ℕ) :
    G.interpretLTL (.or φ ψ) = .or (G.interpretLTL φ) (G.interpretLTL ψ) := by
  unfold interpretLTL; simp

@[simp]
theorem interpretLTL_next (G : FinGame) (φ : LTL ℕ) :
    G.interpretLTL (.next φ) = .next (G.interpretLTL φ) := by
  unfold interpretLTL; simp

theorem sat_interpretLTL (G : FinGame) (w : ℕ → Set (Fin (G.propsMinusOne + 1)))
    (t : ℕ) (φ : LTL ℕ) :
    LTL.Sat w t (G.interpretLTL φ) ↔
      LTL.Sat (fun k => (fun p : ℕ =>
        (⟨p % (G.propsMinusOne + 1), Nat.mod_lt p (Nat.succ_pos _)⟩ :
          Fin (G.propsMinusOne + 1))) ⁻¹' w k) t φ := by
  unfold interpretLTL
  exact LTL.sat_map _ w t φ

/-- Transition lookup on raw indices. -/
def transRaw (G : FinGame) (s idx : ℕ) : ℕ :=
  ((G.transTable.getD s []).getD idx 0) % (G.statesMinusOne + 1)

theorem transRaw_eq (G : FinGame) (s idx : ℕ) :
    G.transRaw s idx = ((G.transTable.getD s []).getD idx 0) % (G.statesMinusOne + 1) := by
  unfold transRaw; rfl

theorem transRaw_lt (G : FinGame) (s idx : ℕ) : G.transRaw s idx < G.statesMinusOne + 1 := by
  unfold transRaw
  exact Nat.mod_lt _ (Nat.succ_pos _)

/-- Labelling lookup on raw indices. -/
def labelRaw (G : FinGame) (s p : ℕ) : Bool :=
  (G.labelTable.getD s []).getD p false

theorem labelRaw_eq (G : FinGame) (s p : ℕ) :
    G.labelRaw s p = (G.labelTable.getD s []).getD p false := by
  unfold labelRaw; rfl

/-- Non-negative rational cost lookup from `costTable`. -/
noncomputable def costVal (G : FinGame) (s idx i : ℕ) : NNReal :=
  let entry := ((G.costTable.getD s []).getD idx []).getD i (0, 0)
  (entry.1 : NNReal) / ((entry.2 + 1 : ℕ) : NNReal)

/-- Underlying mathematical `ConcurrentGame` denoted by `G`. -/
noncomputable abbrev toConcurrentGame (G : FinGame) :
    ConcurrentGame.{0, 0, 0, 0} (Fin (G.propsMinusOne + 1)) where
  S := Fin (G.statesMinusOne + 1)
  fintypeS := inferInstance
  nonemptyS := ⟨0⟩
  Agent := Fin G.actionCounts.length
  fintypeAgent := inferInstance
  Ac := fun i => Fin (G.actionCounts[i] + 1)
  fintypeAc := fun _ => inferInstance
  nonemptyAc := fun _ => ⟨0⟩
  trans := fun s α =>
    ⟨G.transRaw s.val (encodeProfile G.actionCounts α), G.transRaw_lt _ _⟩
  label := fun s => { p | G.labelRaw s.val p.val = true }
  s₀ := 0
  cost := fun s α i => G.costVal s.val (encodeProfile G.actionCounts α) i.val
  goal := fun i => G.interpretLTL (G.goals.getD i.val .top)

/-- Cost-free concrete game `G⁰` obtained by clearing `costTable`. -/
abbrev costFreeFin (G : FinGame) : FinGame :=
  { G with costTable := [] }

theorem costFreeFin_toConcurrentGame (G : FinGame) :
    G.costFreeFin.toConcurrentGame = G.toConcurrentGame.costFree := by
  have hcost : ∀ (s : Fin (G.statesMinusOne + 1))
      (α : ∀ i : Fin G.actionCounts.length, Fin (G.actionCounts[i] + 1))
      (i : Fin G.actionCounts.length),
      G.costFreeFin.costVal s.val (encodeProfile G.actionCounts α) i.val = 0 := by
    intro s α i
    unfold costVal
    simp
  have hfun : (fun (s : Fin (G.statesMinusOne + 1))
      (α : ∀ i : Fin G.actionCounts.length, Fin (G.actionCounts[i] + 1))
      (i : Fin G.actionCounts.length) =>
      G.costFreeFin.costVal s.val (encodeProfile G.actionCounts α) i.val) =
      fun _ _ _ => 0 := by
    funext s α i
    exact hcost s α i
  change ({ toArenaStructure := G.toConcurrentGame.toArenaStructure
            cost := _
            goal := G.toConcurrentGame.goal } :
          ConcurrentGame (Fin (G.propsMinusOne + 1))) = _
  rw [hfun]

/-- Tuple representation of `FinGame` for canonical binary encoding. -/
abbrev Rep : Type :=
  ℕ × ℕ × List ℕ × List (List ℕ) × List (List Bool) × List (List (List (ℕ × ℕ))) × List (LTL ℕ)

/-- Convert a `FinGame` to its tuple representation. -/
def toRep (G : FinGame) : Rep :=
  (G.statesMinusOne, G.propsMinusOne, G.actionCounts, G.transTable, G.labelTable, G.costTable,
    G.goals)

/-- Reconstruct a `FinGame` from its tuple representation. -/
def ofRep (r : Rep) : FinGame :=
  ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2⟩

theorem toRep_ofRep (r : Rep) : (ofRep r).toRep = r := by
  rfl

theorem ofRep_toRep (G : FinGame) : ofRep G.toRep = G := by
  rfl

theorem toRep_injective : Function.Injective toRep := by
  intro G₁ G₂ h
  have := congrArg ofRep h
  simpa only [ofRep_toRep] using this

/-- Canonical binary encoding of `FinGame.Rep`. -/
def encRep : Rep ↪ List Bool :=
  encPair encUnary
    (encPair encUnary
      (encPair (encList encUnary)
        (encPair (encList (encList encUnary))
          (encPair (encList encBits)
            (encPair (encList (encList (encList (encPair encNat encNat))))
              (encList encLTLNat))))))

end FinGame

/-- Canonical binary encoding of finite concurrent games `FinGame ↪ List Bool`. -/
def encFinGame : FinGame ↪ List Bool :=
  Function.Embedding.trans ⟨FinGame.toRep, FinGame.toRep_injective⟩ FinGame.encRep

/-- Canonical binary encoding of `(FinGame, LTL ℕ)` decision-problem instances. -/
def encFinGameGoal : FinGame × LTL ℕ ↪ List Bool :=
  encPair encFinGame encLTLNat

theorem encFinGameGoal_eq : encFinGameGoal = encPair encFinGame encLTLNat := by
  rfl

theorem encFinGame_apply (G : FinGame) : encFinGame G = FinGame.encRep G.toRep := by
  unfold encFinGame; rfl

theorem computableInPolyTime_toRep :
    ComputableInPolyTime FinGame.toRep encFinGame FinGame.encRep :=
  ComputableInPolyTime.of_eq fun G => (encFinGame_apply G).symm

theorem computableInPolyTime_ofRep_fn :
    ComputableInPolyTime FinGame.ofRep FinGame.encRep encFinGame :=
  ComputableInPolyTime.of_eq fun r => by rw [encFinGame_apply, FinGame.toRep_ofRep]

theorem computableInPolyTime_ofRep {α : Type} {encIn : α ↪ List Bool} {f : α → FinGame}
    (hf : ComputableInPolyTime (fun a => (f a).toRep) encIn FinGame.encRep) :
    ComputableInPolyTime f encIn encFinGame := by
  have h := computableInPolyTime_ofRep_fn.comp hf
  simpa only [Function.comp_def, FinGame.ofRep_toRep] using h

theorem computableInPolyTime_mkFinGame {α : Type} {encIn : α ↪ List Bool}
    {fS fP : α → ℕ} {fA : α → List ℕ} {fTr : α → List (List ℕ)}
    {fLab : α → List (List Bool)} {fCost : α → List (List (List (ℕ × ℕ)))}
    {fGoals : α → List (LTL ℕ)}
    (hS : ComputableInPolyTime fS encIn encUnary)
    (hP : ComputableInPolyTime fP encIn encUnary)
    (hA : ComputableInPolyTime fA encIn (encList encUnary))
    (hTr : ComputableInPolyTime fTr encIn (encList (encList encUnary)))
    (hLab : ComputableInPolyTime fLab encIn (encList encBits))
    (hCost : ComputableInPolyTime fCost encIn
      (encList (encList (encList (encPair encNat encNat)))))
    (hGoals : ComputableInPolyTime fGoals encIn (encList encLTLNat)) :
    ComputableInPolyTime
      (fun a => FinGame.mk (fS a) (fP a) (fA a) (fTr a) (fLab a) (fCost a) (fGoals a))
      encIn encFinGame := by
  apply computableInPolyTime_ofRep
  unfold FinGame.encRep FinGame.toRep
  exact hS.prod (hP.prod (hA.prod (hTr.prod (hLab.prod (hCost.prod hGoals)))))

theorem computableInPolyTime_costFreeFin :
    ComputableInPolyTime FinGame.costFreeFin encFinGame encFinGame := by
  apply computableInPolyTime_ofRep
  have hrep : ComputableInPolyTime FinGame.toRep encFinGame FinGame.encRep :=
    computableInPolyTime_toRep
  unfold FinGame.encRep at hrep ⊢
  let e6 := encList encLTLNat
  let e5 := encList (encList (encList (encPair encNat encNat)))
  let e4 := encList encBits
  let e3 := encList (encList encUnary)
  let e2 := encList encUnary
  have h0 := (ComputableInPolyTime.fst encUnary _).comp hrep
  have hr1 := (ComputableInPolyTime.snd encUnary _).comp hrep
  have h1 := (ComputableInPolyTime.fst encUnary _).comp hr1
  have hr2 := (ComputableInPolyTime.snd encUnary _).comp hr1
  have h2 := (ComputableInPolyTime.fst e2 _).comp hr2
  have hr3 := (ComputableInPolyTime.snd e2 _).comp hr2
  have h3 := (ComputableInPolyTime.fst e3 _).comp hr3
  have hr4 := (ComputableInPolyTime.snd e3 _).comp hr3
  have h4 := (ComputableInPolyTime.fst e4 _).comp hr4
  have hr5 := (ComputableInPolyTime.snd e4 _).comp hr4
  have h6 := (ComputableInPolyTime.snd e5 e6).comp hr5
  exact h0.prod (h1.prod (h2.prod (h3.prod (h4.prod ((ComputableInPolyTime.const []).prod h6)))))

theorem computableInPolyTime_finGame_statesMinusOne :
    ComputableInPolyTime FinGame.statesMinusOne encFinGame encUnary := by
  have h := computableInPolyTime_toRep
  unfold FinGame.encRep FinGame.toRep at h
  exact (ComputableInPolyTime.fst encUnary _).comp h

theorem computableInPolyTime_finGame_propsMinusOne :
    ComputableInPolyTime FinGame.propsMinusOne encFinGame encUnary := by
  have h := computableInPolyTime_toRep
  unfold FinGame.encRep FinGame.toRep at h
  exact (ComputableInPolyTime.fst encUnary _).comp ((ComputableInPolyTime.snd encUnary _).comp h)

theorem computableInPolyTime_finGame_actionCounts :
    ComputableInPolyTime FinGame.actionCounts encFinGame (encList encUnary) := by
  have h := computableInPolyTime_toRep
  unfold FinGame.encRep FinGame.toRep at h
  exact (ComputableInPolyTime.fst (encList encUnary) _).comp
    ((ComputableInPolyTime.snd encUnary _).comp ((ComputableInPolyTime.snd encUnary _).comp h))

theorem computableInPolyTime_finGame_transTable :
    ComputableInPolyTime FinGame.transTable encFinGame (encList (encList encUnary)) := by
  have h := computableInPolyTime_toRep
  unfold FinGame.encRep FinGame.toRep at h
  exact (ComputableInPolyTime.fst (encList (encList encUnary)) _).comp
    ((ComputableInPolyTime.snd (encList encUnary) _).comp
      ((ComputableInPolyTime.snd encUnary _).comp ((ComputableInPolyTime.snd encUnary _).comp h)))

theorem computableInPolyTime_finGame_labelTable :
    ComputableInPolyTime FinGame.labelTable encFinGame (encList encBits) := by
  have h := computableInPolyTime_toRep
  unfold FinGame.encRep FinGame.toRep at h
  exact (ComputableInPolyTime.fst (encList encBits) _).comp
    ((ComputableInPolyTime.snd (encList (encList encUnary)) _).comp
      ((ComputableInPolyTime.snd (encList encUnary) _).comp
        ((ComputableInPolyTime.snd encUnary _).comp
          ((ComputableInPolyTime.snd encUnary _).comp h))))

theorem computableInPolyTime_finGame_goals :
    ComputableInPolyTime FinGame.goals encFinGame (encList encLTLNat) := by
  have h := computableInPolyTime_toRep
  unfold FinGame.encRep FinGame.toRep at h
  exact (ComputableInPolyTime.snd (encList (encList (encList (encPair encNat encNat))))
      (encList encLTLNat)).comp
    ((ComputableInPolyTime.snd (encList encBits) _).comp
      ((ComputableInPolyTime.snd (encList (encList encUnary)) _).comp
        ((ComputableInPolyTime.snd (encList encUnary) _).comp
          ((ComputableInPolyTime.snd encUnary _).comp
            ((ComputableInPolyTime.snd encUnary _).comp h)))))

/-! ### Computational Decision Problems and Polynomial-Time Reductions -/

/-- **Nash equilibrium existence in cost-free games** (`thm:ne`, `main.tex:343-346`):
given `G`, decide whether `NE(𝒢⁰) ≠ ∅`. -/
def NEExistenceProblem : Set FinGame :=
  { G | G.toConcurrentGame.NashEqCostFree.Nonempty }

/-- **E-Nash problem** (`main.tex:396, 403`): given `(G, Υ)`, decide whether
`NE_Υ(𝒢⁰) ≠ ∅`. -/
def ENashProblem : Set (FinGame × LTL ℕ) :=
  { p | (p.1.toConcurrentGame.NashEqCostFreeGoal (p.1.interpretLTL p.2)).Nonempty }

/-- **E-Nash Implementation** (`main.tex:391-394, 399`): given `(G, Υ)`, decide whether
`ENI(𝒢, Υ) ≠ ∅`. -/
def ENashImplProblem : Set (FinGame × LTL ℕ) :=
  { p | (p.1.toConcurrentGame.ENI (p.1.interpretLTL p.2)).Nonempty }

/-- **Static E-Nash Implementation** (`main.tex:399`): given `(G, Υ)`, decide whether
`StaticENI(𝒢, Υ) ≠ ∅`. -/
def StaticENashImplProblem : Set (FinGame × LTL ℕ) :=
  { p | (p.1.toConcurrentGame.StaticENI (p.1.interpretLTL p.2)).Nonempty }

/-- **A-Nash Implementation** (`main.tex:418-420, 506`): given `(G, Υ)`, decide whether
`ANI(𝒢, Υ) ≠ ∅`. -/
def ANashImplProblem : Set (FinGame × LTL ℕ) :=
  { p | (p.1.toConcurrentGame.ANI (p.1.interpretLTL p.2)).Nonempty }

theorem mem_NEExistenceProblem_iff (G : FinGame) :
    G ∈ NEExistenceProblem ↔ G.toConcurrentGame.NashEqCostFree.Nonempty := by
  unfold NEExistenceProblem; rfl

theorem mem_ENashProblem_iff (p : FinGame × LTL ℕ) :
    p ∈ ENashProblem ↔
      (p.1.toConcurrentGame.NashEqCostFreeGoal (p.1.interpretLTL p.2)).Nonempty := by
  unfold ENashProblem; rfl

theorem mem_ENashImplProblem_iff (p : FinGame × LTL ℕ) :
    p ∈ ENashImplProblem ↔ (p.1.toConcurrentGame.ENI (p.1.interpretLTL p.2)).Nonempty := by
  unfold ENashImplProblem; rfl

theorem mem_StaticENashImplProblem_iff (p : FinGame × LTL ℕ) :
    p ∈ StaticENashImplProblem ↔
      (p.1.toConcurrentGame.StaticENI (p.1.interpretLTL p.2)).Nonempty := by
  unfold StaticENashImplProblem; rfl

theorem mem_ANashImplProblem_iff (p : FinGame × LTL ℕ) :
    p ∈ ANashImplProblem ↔ (p.1.toConcurrentGame.ANI (p.1.interpretLTL p.2)).Nonempty := by
  unfold ANashImplProblem; rfl

/-- E-Nash Implementation coincides extensionally with E-Nash on `𝒢⁰` (`main.tex:403`). -/
theorem eNashImpl_eq_eNash : ENashImplProblem = ENashProblem := by
  ext ⟨G, Υ⟩
  exact (G.toConcurrentGame.eni_nonempty_iff_costFree (G.interpretLTL Υ)).1

/-- Static E-Nash Implementation coincides extensionally with E-Nash on `𝒢⁰` (`main.tex:405`). -/
theorem staticENashImpl_eq_eNash : StaticENashImplProblem = ENashProblem := by
  ext ⟨G, Υ⟩
  exact (G.toConcurrentGame.eni_nonempty_iff_costFree (G.interpretLTL Υ)).2

/-- Polynomial-time reduction from `NE(𝒢⁰) ≠ ∅` to `E-Nash` via `G ↦ (G, ⊤)`. -/
theorem polyTimeReducible_neExistence_eNash :
    PolyTimeReducible encFinGame encFinGameGoal NEExistenceProblem ENashProblem := by
  refine ⟨fun G => (G, LTL.top),
    ComputableInPolyTime.id'.prod (ComputableInPolyTime.const LTL.top), ?_⟩
  intro G
  change G.toConcurrentGame.NashEqCostFree.Nonempty ↔
    (G.toConcurrentGame.NashEqCostFreeGoal (G.interpretLTL LTL.top)).Nonempty
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, (G.toConcurrentGame.mem_nashEqCostFreeGoal_iff _ σ).mpr ⟨hσ, ?_⟩⟩
    rw [FinGame.interpretLTL_top, Run.satisfies_iff, LTL.sat_top]
    trivial
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, ((G.toConcurrentGame.mem_nashEqCostFreeGoal_iff _ σ).mp hσ).1⟩

/-- Polynomial-time reduction from `NE(𝒢⁰) ≠ ∅` to `E-Nash Implementation` via `G ↦ (G⁰, ⊤)`
(`main.tex:403`). -/
theorem polyTimeReducible_neExistence_eNashImpl :
    PolyTimeReducible encFinGame encFinGameGoal NEExistenceProblem ENashImplProblem := by
  refine ⟨fun G => (G.costFreeFin, LTL.top),
    computableInPolyTime_costFreeFin.prod (ComputableInPolyTime.const LTL.top), ?_⟩
  intro G
  have h1 : (G.costFreeFin, LTL.top) ∈ ENashImplProblem ↔
      (G.costFreeFin, LTL.top) ∈ ENashProblem := by
    rw [eNashImpl_eq_eNash]
  rw [h1]
  change G.toConcurrentGame.NashEqCostFree.Nonempty ↔
    (G.costFreeFin.toConcurrentGame.NashEqCostFreeGoal
      (G.costFreeFin.interpretLTL LTL.top)).Nonempty
  rw [FinGame.interpretLTL_top, G.costFreeFin_toConcurrentGame]
  have hcf : ∀ σ, σ ∈ G.toConcurrentGame.costFree.NashEqCostFree ↔
      σ ∈ G.toConcurrentGame.NashEqCostFree := by
    intro σ
    rw [G.toConcurrentGame.costFree.mem_nashEqCostFree_iff,
      G.toConcurrentGame.mem_nashEqCostFree_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, (G.toConcurrentGame.costFree.mem_nashEqCostFreeGoal_iff _ σ).mpr
      ⟨(hcf σ).mpr hσ, ?_⟩⟩
    rw [Run.satisfies_iff, LTL.sat_top]
    trivial
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, (hcf σ).mp ((G.toConcurrentGame.costFree.mem_nashEqCostFreeGoal_iff _ σ).mp hσ).1⟩

/-- Polynomial-time reduction from `NE(𝒢⁰) ≠ ∅` to `Static E-Nash Implementation` via
`G ↦ (G⁰, ⊤)` (`main.tex:405`). -/
theorem polyTimeReducible_neExistence_staticENashImpl :
    PolyTimeReducible encFinGame encFinGameGoal NEExistenceProblem StaticENashImplProblem := by
  rw [staticENashImpl_eq_eNash, ← eNashImpl_eq_eNash]
  exact polyTimeReducible_neExistence_eNashImpl

/-- Polynomial-time reduction from `NE(𝒢⁰) ≠ ∅` to `A-Nash Implementation` via `G ↦ (G⁰, ⊤)`
(`main.tex:506`). -/
theorem polyTimeReducible_neExistence_aNashImpl :
    PolyTimeReducible encFinGame encFinGameGoal NEExistenceProblem ANashImplProblem := by
  refine ⟨fun G => (G.costFreeFin, LTL.top),
    computableInPolyTime_costFreeFin.prod (ComputableInPolyTime.const LTL.top), ?_⟩
  intro G
  change G.toConcurrentGame.NashEqCostFree.Nonempty ↔
    (G.costFreeFin.toConcurrentGame.ANI (G.costFreeFin.interpretLTL LTL.top)).Nonempty
  rw [FinGame.interpretLTL_top, G.costFreeFin_toConcurrentGame]
  have hcf : ∀ σ, σ ∈ G.toConcurrentGame.costFree.NashEqCostFree ↔
      σ ∈ G.toConcurrentGame.NashEqCostFree := by
    intro σ
    rw [G.toConcurrentGame.costFree.mem_nashEqCostFree_iff,
      G.toConcurrentGame.mem_nashEqCostFree_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨DynamicTax.zero G.toConcurrentGame.toArenaStructure, ?_⟩
    rw [G.toConcurrentGame.costFree.mem_ANI_iff]
    refine ⟨⟨σ, ?_⟩, fun τ _ => ?_⟩
    · rw [G.toConcurrentGame.costFree.mem_nashEq_iff]
      intro i σi' hpref
      obtain ⟨hdev, hnot⟩ := (G.toConcurrentGame.pref_costFree_iff i _ _).mp hpref
      exact hnot ((G.toConcurrentGame.mem_nashEqCostFree_iff σ).mp hσ i σi' hdev)
    · rw [Run.satisfies_iff, LTL.sat_top]
      trivial
  · rintro ⟨T, hT⟩
    rw [G.toConcurrentGame.costFree.mem_ANI_iff] at hT
    obtain ⟨⟨σ, hσ⟩, -⟩ := hT
    exact ⟨σ, (hcf σ).mp (G.toConcurrentGame.costFree.nashEq_subset_costFree T hσ)⟩

end

end Papers.arxiv_2307_05076
