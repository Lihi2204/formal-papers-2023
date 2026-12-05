module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v2, https://arxiv.org/abs/2312.03076v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.Defs
public import Papers.arxiv_2312_03076.Subroutines
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Alphabet Protocol Helpers and Exact Family Sampling

Reusable communication protocol builders (`aliceSendFin`, `bobSendFin`, round bounds) and exact
finite sampling (`exists_family_samplePMF`, `prod_toOuterMeasure_setProd`, `pi_toOuterMeasure_pi`).
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

/-! ### Finite-alphabet sending helpers and round bounds -/

section SendFin

variable {X Y Z : Type*}

/-- Changing the previous speaker changes `protocolRoundsAux` by at most `1`. -/
theorem protocolRoundsAux_le_add_one (p : Protocol X Y Z) (prev₁ prev₂ : Option Bool) :
    protocolRoundsAux prev₁ p ≤ protocolRoundsAux prev₂ p + 1 := by
  induction p with
  | output _ => simp
  | alice _ p₀ p₁ _ _ =>
    cases prev₁ with
    | none =>
      cases prev₂ with
      | none => simp only [protocolRoundsAux_alice_none]; omega
      | some b₂ =>
        cases b₂ <;> simp only [protocolRoundsAux_alice_none, protocolRoundsAux_alice_false,
          protocolRoundsAux_alice_true] <;> omega
    | some b₁ =>
      cases b₁ <;> cases prev₂ with
      | none =>
        simp only [protocolRoundsAux_alice_none, protocolRoundsAux_alice_false,
          protocolRoundsAux_alice_true]; omega
      | some b₂ =>
        cases b₂ <;> simp only [protocolRoundsAux_alice_false, protocolRoundsAux_alice_true] <;>
          omega
  | bob _ p₀ p₁ _ _ =>
    cases prev₁ with
    | none =>
      cases prev₂ with
      | none => simp only [protocolRoundsAux_bob_none]; omega
      | some b₂ =>
        cases b₂ <;> simp only [protocolRoundsAux_bob_none, protocolRoundsAux_bob_false,
          protocolRoundsAux_bob_true] <;> omega
    | some b₁ =>
      cases b₁ <;> cases prev₂ with
      | none =>
        simp only [protocolRoundsAux_bob_none, protocolRoundsAux_bob_false,
          protocolRoundsAux_bob_true]; omega
      | some b₂ =>
        cases b₂ <;> simp only [protocolRoundsAux_bob_false, protocolRoundsAux_bob_true] <;> omega

/-- Round bound for `Protocol.aliceSend` when the previous speaker was Alice (`some false`). -/
theorem protocolRoundsAux_aliceSend_same {n r : ℕ} (msg : X → BitString n)
    (cont : BitString n → Protocol X Y Z) (h : ∀ m, protocolRoundsAux (some false) (cont m) ≤ r) :
    protocolRoundsAux (some false) (Protocol.aliceSend n msg cont) ≤ r := by
  induction n with
  | zero => simpa [Protocol.aliceSend] using h _
  | succ n ih =>
    simp only [Protocol.aliceSend, protocolRoundsAux_alice_false]
    have h₀ := ih (fun x => Fin.tail (msg x)) (fun m => cont (Fin.cons false m)) fun m => h _
    have h₁ := ih (fun x => Fin.tail (msg x)) (fun m => cont (Fin.cons true m)) fun m => h _
    exact max_le h₀ h₁

/-- Round bound for `Protocol.aliceSend` from any previous speaker. -/
theorem protocolRoundsAux_aliceSend_le {n r : ℕ} (msg : X → BitString n)
    (cont : BitString n → Protocol X Y Z) (prev : Option Bool)
    (h : ∀ m, protocolRoundsAux (some false) (cont m) ≤ r) :
    protocolRoundsAux prev (Protocol.aliceSend n msg cont) ≤
      (if prev = some false then 0 else 1) + r := by
  cases n with
  | zero =>
    simp only [Protocol.aliceSend]
    by_cases hp : prev = some false
    · subst hp; simpa using h _
    · simp only [hp, ↓reduceIte]
      have h1 := protocolRoundsAux_le_add_one (cont Fin.elim0) prev (some false)
      have h2 := h Fin.elim0
      omega
  | succ n =>
    simp only [Protocol.aliceSend]
    have h₀ := protocolRoundsAux_aliceSend_same (fun x => Fin.tail (msg x))
      (fun m => cont (Fin.cons false m)) fun m => h _
    have h₁ := protocolRoundsAux_aliceSend_same (fun x => Fin.tail (msg x))
      (fun m => cont (Fin.cons true m)) fun m => h _
    have hmax : max (protocolRoundsAux (some false) (Protocol.aliceSend n
        (fun x => Fin.tail (msg x)) (fun m => cont (Fin.cons false m))))
      (protocolRoundsAux (some false) (Protocol.aliceSend n (fun x => Fin.tail (msg x))
        (fun m => cont (Fin.cons true m)))) ≤ r := max_le h₀ h₁
    cases prev with
    | none => simp only [protocolRoundsAux_alice_none, ↓reduceIte, reduceCtorEq]; omega
    | some b =>
      cases b <;> simp only [protocolRoundsAux_alice_false, protocolRoundsAux_alice_true,
        ↓reduceIte, Option.some.injEq, Bool.true_eq_false] <;> omega

/-- `protocolRoundsAux` swaps `some false` and `some true` under `Protocol.swap`. -/
theorem protocolRoundsAux_swap (p : Protocol X Y Z) (prev : Option Bool) :
    protocolRoundsAux prev p.swap = protocolRoundsAux (prev.map Bool.not) p := by
  induction p generalizing prev with
  | output _ => simp [Protocol.swap]
  | alice _ p₀ p₁ ih₀ ih₁ =>
    cases prev with
    | none => simp [Protocol.swap, ih₀, ih₁]
    | some b => cases b <;> simp [Protocol.swap, ih₀, ih₁]
  | bob _ p₀ p₁ ih₀ ih₁ =>
    cases prev with
    | none => simp [Protocol.swap, ih₀, ih₁]
    | some b => cases b <;> simp [Protocol.swap, ih₀, ih₁]

/-- Round bound for `Protocol.bobSend` when the previous speaker was Bob (`some true`). -/
theorem protocolRoundsAux_bobSend_same {n r : ℕ} (msg : Y → BitString n)
    (cont : BitString n → Protocol X Y Z) (h : ∀ m, protocolRoundsAux (some true) (cont m) ≤ r) :
    protocolRoundsAux (some true) (Protocol.bobSend n msg cont) ≤ r := by
  unfold Protocol.bobSend
  rw [protocolRoundsAux_swap]
  simpa using protocolRoundsAux_aliceSend_same msg (fun m => (cont m).swap) fun m => by
    rw [protocolRoundsAux_swap]; simpa using h m

/-- Round bound for `Protocol.bobSend` from any previous speaker. -/
theorem protocolRoundsAux_bobSend_le {n r : ℕ} (msg : Y → BitString n)
    (cont : BitString n → Protocol X Y Z) (prev : Option Bool)
    (h : ∀ m, protocolRoundsAux (some true) (cont m) ≤ r) :
    protocolRoundsAux prev (Protocol.bobSend n msg cont) ≤
      (if prev = some true then 0 else 1) + r := by
  unfold Protocol.bobSend
  rw [protocolRoundsAux_swap]
  have hbound := protocolRoundsAux_aliceSend_le msg (fun m => (cont m).swap)
    (prev.map Bool.not) fun m => by
      rw [protocolRoundsAux_swap]; simpa using h m
  have hiff : (prev.map Bool.not = some false) ↔ (prev = some true) := by
    cases prev with
    | none => simp
    | some b => cases b <;> simp
  simpa [hiff] using hbound

/-- Binary encoding of `x : Fin N` as a `k`-bit string. -/
def encodeFin {N : ℕ} (k : ℕ) (x : Fin N) : BitString k :=
  fun j => x.val.testBit j.val

/-- Reconstruct a natural number from a `k`-bit string (little-endian). -/
def bitsToNat : {k : ℕ} → BitString k → ℕ
  | 0, _ => 0
  | _ + 1, v => (if v 0 then 1 else 0) + 2 * bitsToNat (Fin.tail v)

theorem bitsToNat_encodeFin {N : ℕ} (k : ℕ) (x : Fin N) :
    bitsToNat (encodeFin k x) = x.val % 2 ^ k := by
  have hgen : ∀ (k' n : ℕ), bitsToNat (fun j : Fin k' => n.testBit j.val) = n % 2 ^ k' := by
    intro k'
    induction k' with
    | zero => intro n; simp [bitsToNat, Nat.mod_one]
    | succ k' ih =>
      intro n
      have htail : (Fin.tail (fun j : Fin (k' + 1) => n.testBit j.val)) =
          (fun j : Fin k' => (n / 2).testBit j.val) := by
        funext j
        simp [Fin.tail, Nat.testBit_div_two]
      rw [bitsToNat, htail, ih (n / 2)]
      simp only [Fin.val_zero]
      have h0 : n.testBit 0 = decide (n % 2 = 1) := Nat.testBit_zero n
      have hmod : n % 2 ^ (k' + 1) = n % 2 + 2 * ((n / 2) % 2 ^ k') := by
        have h1 : n % (2 * 2 ^ k') / 2 = (n / 2) % 2 ^ k' :=
          Nat.mod_mul_right_div_self n 2 (2 ^ k')
        have h2 : n % (2 * 2 ^ k') % 2 = n % 2 :=
          Nat.mod_mod_of_dvd n ⟨2 ^ k', rfl⟩
        have h3 := (Nat.mod_add_div (n % (2 * 2 ^ k')) 2).symm
        rw [pow_succ', h3, h2, h1]
      rw [hmod]
      simp only [h0]
      have h2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases h2 with h2 | h2 <;> simp [h2]
  exact hgen k x.val

/-- Decode a `k`-bit string into `Fin N` (clamping out-of-range bit strings to `0`). -/
def decodeFin {N : ℕ} (hN : 0 < N) (k : ℕ) (v : BitString k) : Fin N :=
  if h : bitsToNat v < N then ⟨bitsToNat v, h⟩ else ⟨0, hN⟩

theorem decodeFin_encodeFin {N : ℕ} (hN : 0 < N) (k : ℕ) (hk : N ≤ 2 ^ k) (x : Fin N) :
    decodeFin hN k (encodeFin k x) = x := by
  have hlt : x.val < 2 ^ k := lt_of_lt_of_le x.isLt hk
  have hmod : x.val % 2 ^ k = x.val := Nat.mod_eq_of_lt hlt
  unfold decodeFin
  rw [bitsToNat_encodeFin, hmod]
  simp [x.isLt]

/-- Alice sends an element of `Fin N` using `Nat.clog 2 N` bits. -/
def aliceSendFin {N : ℕ} (hN : 0 < N) (msg : X → Fin N) (cont : Fin N → Protocol X Y Z) :
    Protocol X Y Z :=
  Protocol.aliceSend (Nat.clog 2 N) (fun x => encodeFin (Nat.clog 2 N) (msg x))
    (fun v => cont (decodeFin hN (Nat.clog 2 N) v))

/-- Bob sends an element of `Fin N` using `Nat.clog 2 N` bits. -/
def bobSendFin {N : ℕ} (hN : 0 < N) (msg : Y → Fin N) (cont : Fin N → Protocol X Y Z) :
    Protocol X Y Z :=
  Protocol.bobSend (Nat.clog 2 N) (fun y => encodeFin (Nat.clog 2 N) (msg y))
    (fun v => cont (decodeFin hN (Nat.clog 2 N) v))

@[simp]
theorem run_aliceSendFin {N : ℕ} (hN : 0 < N) (msg : X → Fin N) (cont : Fin N → Protocol X Y Z)
    (x : X) (y : Y) :
    (aliceSendFin hN msg cont).run x y = (cont (msg x)).run x y := by
  unfold aliceSendFin
  rw [Protocol.run_aliceSend, decodeFin_encodeFin hN _ (Nat.le_pow_clog (by norm_num) N)]

@[simp]
theorem run_bobSendFin {N : ℕ} (hN : 0 < N) (msg : Y → Fin N) (cont : Fin N → Protocol X Y Z)
    (x : X) (y : Y) :
    (bobSendFin hN msg cont).run x y = (cont (msg y)).run x y := by
  unfold bobSendFin
  rw [Protocol.run_bobSend, decodeFin_encodeFin hN _ (Nat.le_pow_clog (by norm_num) N)]

theorem depth_aliceSendFin_le {N d : ℕ} (hN : 0 < N) (msg : X → Fin N)
    (cont : Fin N → Protocol X Y Z) (h : ∀ a, (cont a).depth ≤ d) :
    (aliceSendFin hN msg cont).depth ≤ Nat.clog 2 N + d :=
  Protocol.depth_aliceSend_le fun _ => h _

theorem depth_bobSendFin_le {N d : ℕ} (hN : 0 < N) (msg : Y → Fin N)
    (cont : Fin N → Protocol X Y Z) (h : ∀ b, (cont b).depth ≤ d) :
    (bobSendFin hN msg cont).depth ≤ Nat.clog 2 N + d :=
  Protocol.depth_bobSend_le fun _ => h _

theorem protocolRoundsAux_aliceSendFin_le {N r : ℕ} (hN : 0 < N) (msg : X → Fin N)
    (cont : Fin N → Protocol X Y Z) (prev : Option Bool)
    (h : ∀ a, protocolRoundsAux (some false) (cont a) ≤ r) :
    protocolRoundsAux prev (aliceSendFin hN msg cont) ≤
      (if prev = some false then 0 else 1) + r :=
  protocolRoundsAux_aliceSend_le _ _ prev fun _ => h _

theorem protocolRoundsAux_bobSendFin_le {N r : ℕ} (hN : 0 < N) (msg : Y → Fin N)
    (cont : Fin N → Protocol X Y Z) (prev : Option Bool)
    (h : ∀ b, protocolRoundsAux (some true) (cont b) ≤ r) :
    protocolRoundsAux prev (bobSendFin hN msg cont) ≤
      (if prev = some true then 0 else 1) + r :=
  protocolRoundsAux_bobSend_le _ _ prev fun _ => h _

end SendFin

/-! ### Exact finite sampling from a family of PMFs -/

section FamilySample

/-- Product of two independent PMFs. -/
@[expose] noncomputable def pmfProd {α β : Type*} (p₁ : PMF α) (p₂ : PMF β) : PMF (α × β) :=
  p₁.bind fun a => p₂.map (a, ·)

@[simp]
theorem pmfProd_apply {α β : Type*} (p₁ : PMF α) (p₂ : PMF β) (x : α × β) :
    pmfProd p₁ p₂ x = p₁ x.1 * p₂ x.2 :=
  Cslib.Probability.PMF.bind_map_prodMk_apply p₁ (fun _ => p₂) x

theorem prod_toOuterMeasure_setProd {α β : Type*} [Finite α] [Finite β]
    (p₁ : PMF α) (p₂ : PMF β) (S₁ : Set α) (S₂ : Set β) :
    ((pmfProd p₁ p₂).toOuterMeasure (S₁ ×ˢ S₂)).toReal =
      (p₁.toOuterMeasure S₁).toReal * (p₂.toOuterMeasure S₂).toReal := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal,
    PMF.toOuterMeasure_apply_toReal]
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : a ∈ S₁ <;> by_cases hb : b ∈ S₂ <;>
    simp [ha, hb, Set.mem_prod, pmfProd_apply, ENNReal.toReal_mul]

theorem pi_toOuterMeasure_pi {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    (p : ∀ i, PMF (α i)) (S : ∀ i, Set (α i)) :
    ((PMF.pi p).toOuterMeasure { f | ∀ i, f i ∈ S i }).toReal =
      ∏ i : ι, ((p i).toOuterMeasure (S i)).toReal := by
  classical
  have : ∀ i, Fintype (α i) := fun i => Fintype.ofFinite (α i)
  rw [PMF.toOuterMeasure_apply_toReal]
  simp_rw [PMF.toOuterMeasure_apply_toReal]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : ∀ i, f i ∈ S i
  · simp only [Set.mem_ofPred_eq, hf, implies_true, ↓reduceIte]
    rw [PMF.pi_apply, ENNReal.toReal_prod]
  · simp only [Set.mem_ofPred_eq, hf, ↓reduceIte]
    push Not at hf
    obtain ⟨i₀, hi₀⟩ := hf
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm

/-- Given a finite family `u : A → PMF M` on a nonempty finite alphabet `M`, there is a single
finite `PMF` `ρ` on `Fin N` and a deterministic decoder `sample : A → Fin N → M` such that
`ρ.map (sample a) = u a` for every `a : A`. -/
theorem exists_family_samplePMF {A M : Type*} [Finite A] [Finite M] [Nonempty M]
    (u : A → PMF M) :
    ∃ (N : ℕ) (ρ : PMF (Fin N)) (sample : A → Fin N → M),
      ∀ a z, (ρ.map (sample a) z).toReal = (u a z).toReal := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite M
  let m := Fintype.card M
  have hm : 0 < m := Fintype.card_pos
  let e : Fin m ≃ M := (Fintype.equivFin M).symm
  let cdf : A → ℕ → ℝ := fun a j =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j), (u a (e i)).toReal
  have hcdf_bounds : ∀ a j, 0 ≤ cdf a j ∧ cdf a j ≤ 1 := by
    intro a j
    refine ⟨Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg, ?_⟩
    calc
      cdf a j ≤ ∑ i : Fin m, (u a (e i)).toReal :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
      _ = ∑ z : M, (u a z).toReal := Equiv.sum_comp e (fun z => (u a z).toReal)
      _ = 1 := PMF.sum_toReal (u a)
  have hcdf_zero : ∀ a, cdf a 0 = 0 := by intro a; simp [cdf]
  have hcdf_full : ∀ a, cdf a m = 1 := by
    intro a
    have hfilt : (Finset.univ.filter fun i : Fin m => i.val < m) = Finset.univ := by
      ext i; simp
    simp only [cdf, hfilt]
    rw [Equiv.sum_comp e (fun z => (u a z).toReal), PMF.sum_toReal]
  have hcdf_succ : ∀ a (i : Fin m), cdf a (i.val + 1) = cdf a i.val + (u a (e i)).toReal := by
    intro a i
    have hfilt : (Finset.univ.filter fun j : Fin m => j.val < i.val + 1) =
        insert i (Finset.univ.filter fun j : Fin m => j.val < i.val) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        by_cases heq : j = i
        · exact Or.inl heq
        · right; have : j.val ≠ i.val := fun h' => heq (Fin.ext h'); omega
      · rintro (rfl | h) <;> omega
    have hnotmem : i ∉ Finset.univ.filter (fun j : Fin m => j.val < i.val) := by simp
    simp only [cdf, hfilt, Finset.sum_insert hnotmem]
    ring
  have hcdf_mono : ∀ a {j₁ j₂}, j₁ ≤ j₂ → cdf a j₁ ≤ cdf a j₂ := by
    intro a j₁ j₂ hle
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
      (fun _ _ _ => ENNReal.toReal_nonneg)
  let S : Finset ℝ := (Finset.univ ×ˢ Finset.range (m + 1)).image (fun p => cdf p.1 p.2)
  have hS : ∀ t ∈ S, 0 ≤ t ∧ t ≤ 1 := by
    intro t ht
    obtain ⟨⟨a, j⟩, _, rfl⟩ := Finset.mem_image.mp ht
    exact hcdf_bounds a j
  obtain ⟨N, ρ, val, hval_pos, hval_eq⟩ := exists_thresholdPMF S hS
  -- For each `k : Fin N` and `a : A`, pick the unique `i : Fin m` with `cdf a i < val k ≤ cdf a
  -- (i+1)`.
  have hex : ∀ a (k : Fin N), ∃ i : Fin m, cdf a i.val < val k ∧ val k ≤ cdf a (i.val + 1) := by
    intro a k
    have h1 : ∃ j : ℕ, j ≤ m ∧ val k ≤ cdf a j :=
      ⟨m, le_rfl, by rw [hcdf_full]; exact (hval_pos k).2⟩
    let j₀ := Nat.find h1
    have hj₀ : j₀ ≤ m ∧ val k ≤ cdf a j₀ := Nat.find_spec h1
    have hj₀_pos : 0 < j₀ := by
      by_contra h0
      have : j₀ = 0 := by omega
      rw [this, hcdf_zero] at hj₀
      linarith [(hval_pos k).1]
    refine ⟨⟨j₀ - 1, by omega⟩, ?_, ?_⟩
    · by_contra hle
      push Not at hle
      have hmin := Nat.find_min h1 (show j₀ - 1 < j₀ by omega)
      exact hmin ⟨by omega, hle⟩
    · simpa [Nat.sub_add_cancel hj₀_pos] using hj₀.2
  let sample : A → Fin N → M := fun a k => e (Classical.choose (hex a k))
  refine ⟨N, ρ, sample, fun a z => ?_⟩
  let i₀ : Fin m := e.symm z
  have hi₀ : e i₀ = z := e.apply_symm_apply z
  have hset : { k : Fin N | sample a k = z } =
      { k : Fin N | cdf a i₀.val < val k ∧ val k ≤ cdf a (i₀.val + 1) } := by
    ext k
    simp only [Set.mem_ofPred_eq, sample]
    constructor
    · intro h
      have hidx : Classical.choose (hex a k) = i₀ := e.injective (h.trans hi₀.symm)
      rw [← hidx]
      exact Classical.choose_spec (hex a k)
    · rintro ⟨hlt, hle⟩
      have hspec := Classical.choose_spec (hex a k)
      set j := Classical.choose (hex a k)
      have hjeq : j = i₀ := by
        by_contra hne
        have hlt_or : j.val < i₀.val ∨ i₀.val < j.val := by
          have : j.val ≠ i₀.val := fun h => hne (Fin.ext h)
          omega
        rcases hlt_or with h1 | h1
        · have : cdf a (j.val + 1) ≤ cdf a i₀.val := hcdf_mono a (by omega)
          linarith [hspec.2]
        · have : cdf a (i₀.val + 1) ≤ cdf a j.val := hcdf_mono a (by omega)
          linarith [hspec.1]
      rw [hjeq, hi₀]
  have hmap_eq : (ρ.map (sample a) z).toReal =
      (ρ.toOuterMeasure { k : Fin N | sample a k = z }).toReal := by
    rw [PMF.map_apply, PMF.toOuterMeasure_apply]
    congr 1
    rw [tsum_fintype, tsum_fintype]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : sample a k = z <;> simp [hk, Set.indicator, eq_comm]
  rw [hmap_eq, hset]
  have hmem1 : cdf a i₀.val ∈ S :=
    Finset.mem_image.mpr ⟨(a, i₀.val),
      Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_range.mpr (by omega)⟩, rfl⟩
  have hmem2 : cdf a (i₀.val + 1) ∈ S :=
    Finset.mem_image.mpr ⟨(a, i₀.val + 1),
      Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_range.mpr (by omega)⟩, rfl⟩
  have hsub : { k : Fin N | val k ≤ cdf a i₀.val } ⊆ { k : Fin N | val k ≤ cdf a (i₀.val + 1) } :=
    fun k hk => le_trans hk (hcdf_mono a (Nat.le_succ _))
  have hdiff : { k : Fin N | cdf a i₀.val < val k ∧ val k ≤ cdf a (i₀.val + 1) } =
      { k : Fin N | val k ≤ cdf a (i₀.val + 1) } \ { k : Fin N | val k ≤ cdf a i₀.val } := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_le]; tauto
  rw [hdiff]
  -- Measure of set difference for finite PMF
  have hsum_diff : (ρ.toOuterMeasure ({ k : Fin N | val k ≤ cdf a (i₀.val + 1) } \
      { k : Fin N | val k ≤ cdf a i₀.val })).toReal =
      (ρ.toOuterMeasure { k : Fin N | val k ≤ cdf a (i₀.val + 1) }).toReal -
      (ρ.toOuterMeasure { k : Fin N | val k ≤ cdf a i₀.val }).toReal := by
    rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal,
      PMF.toOuterMeasure_apply_toReal]
    have : ∀ k : Fin N,
        (if k ∈ { k | val k ≤ cdf a (i₀.val + 1) } \ { k | val k ≤ cdf a i₀.val }
          then (ρ k).toReal else 0) =
        (if k ∈ { k | val k ≤ cdf a (i₀.val + 1) } then (ρ k).toReal else 0) -
        (if k ∈ { k | val k ≤ cdf a i₀.val } then (ρ k).toReal else 0) := by
      intro k
      by_cases h1 : val k ≤ cdf a i₀.val
      · have h2 := hsub h1
        simp [Set.mem_sdiff, h1, h2]
      · by_cases h2 : val k ≤ cdf a (i₀.val + 1) <;> simp [Set.mem_sdiff, h1, h2]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    convert this k
  rw [hsum_diff, hval_eq _ hmem2, hval_eq _ hmem1, hcdf_succ, hi₀]
  ring

end FamilySample


end Papers.arxiv_2312_03076
