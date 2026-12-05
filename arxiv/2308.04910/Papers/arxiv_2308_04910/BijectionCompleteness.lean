module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Brinke, Erich Grädel, Lovro
   Mrkonjić, "Ehrenfeucht-Fra\"iss\'e Games in Semiring Semantics", arXiv:2308.04910 (v1),
   https://arxiv.org/abs/2308.04910v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2308_04910.Games
public import Papers.arxiv_2308_04910.ProvenanceSemirings
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! # Bijection-Game Completeness on `ℕ` and `ℕ[X]`
Section 3.2 (`lem-complN`, `thm-complN`, `lem-complNX`, `thm-complNX`, `thm-soundcomplNNX`) of
Brinke, Grädel, and Mrkonjić (`arXiv:2308.04910v1`), including counterexamples to `natChiRaw`,
sharp conditions for `natChiRaw`, and the repaired formula `natChi` under standard Lean axioms. -/

public section
namespace Papers.arxiv_2308_04910
open FirstOrder Finset
universe u v w w'

/-! ### Combinatorial power-sum lemma (`lem-complN`) and radix bounds -/

/-- Exponent `max 1 (d * l)` witnessing the power-sum multiset lemma. -/
def complNExp (l d : ℕ) : ℕ := max 1 (d * l)
theorem complNExp_def (l d : ℕ) : complNExp l d = max 1 (d * l) := by rfl
theorem one_le_complNExp (l d : ℕ) : 1 ≤ complNExp l d := le_max_left 1 (d * l)

section ComplNHelpers
variable {α β : Type*} [Fintype α] [Fintype β]
private lemma mul_pred_pow_lt {K M d m : ℕ} (hK : K < 2 ^ M) (hm : 2 ≤ m) (hmd : m ≤ d) :
    K * (m - 1) ^ (d * M) < m ^ (d * M) := by
  have hs (n : ℕ) : (n + 1) * (m - 1) ^ n + (m - 1) ^ (n + 1) ≤ m ^ (n + 1) := by
    induction n with | zero => simp; omega | succ n ih => calc _
      _ = ((n + 1) * (m - 1) ^ n + (m - 1) ^ (n + 1)) * (m - 1) + (m - 1) ^ (n + 1) := by ring
      _ ≤ m ^ (n + 1) * (m - 1) + m ^ (n + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.pow_le_pow_left (by omega) _)
      _ = m ^ (n + 2) := by rw [← mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ m), ← pow_succ]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have h2m : 2 * (m - 1) ^ (k + 1) ≤ m ^ (k + 1) := (by rw [pow_succ', two_mul]; gcongr; omega :
    2 * (m - 1) ^ (k + 1) ≤ (k + 1) * (m - 1) ^ k + (m - 1) ^ (k + 1)).trans (hs k)
  exact (Nat.mul_lt_mul_of_pos_right hK (pow_pos (by omega) _)).trans_le <| by
    rw [pow_mul, pow_mul, ← mul_pow]; exact Nat.pow_le_pow_left h2m M
private lemma two_mul_add_lt {c₂ d m : ℕ} (hm : 2 ≤ m) (hmd : m ≤ d) :
    2 * c₂ + c₂ * (m - 1) ^ complNExp (max c₂ 4) d < m ^ complNExp (max c₂ 4) d := by
  have hge : 3 * max c₂ 4 < 2 ^ max c₂ 4 := Nat.le_induction (by decide)
    (fun _ _ ih ↦ by rw [pow_succ']; omega) _ (le_max_right c₂ 4)
  rw [complNExp_def, max_eq_right (Nat.mul_pos (by omega) (by have := le_max_right c₂ 4; omega))]
  exact (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))) _
    |>.trans_eq (by ring : 2 * c₂ * (m - 1) ^ (d * max c₂ 4) + c₂ * (m - 1) ^ (d * max c₂ 4) =
      3 * c₂ * (m - 1) ^ (d * max c₂ 4))).trans_lt
    (mul_pred_pow_lt (by have := le_max_left c₂ 4; omega) hm hmd)
private abbrev cnt (f : α → ℕ) (v : ℕ) := (univ.filter (f · = v)).card
private lemma sum_cnt_eq {d : ℕ} (f : α → ℕ) (hf : ∀ x, f x < d) :
    ∑ v ∈ range d, cnt f v = Fintype.card α := by simpa using (card_eq_sum_card_fiberwise
  (f := f) (s := univ) (t := range d) fun i _ ↦ mem_range.mpr (hf i)).symm
private lemma sum_pow_cnt {d e : ℕ} (f : α → ℕ) (hf : ∀ x, f x < d) :
    ∑ x : α, f x ^ e = ∑ v ∈ range d, cnt f v * v ^ e := by
  rw [← sum_fiberwise_of_maps_to (t := range d) (g := f) fun i _ ↦ mem_range.mpr (hf i)]
  exact sum_congr rfl fun v _ ↦ by
    rw [sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]]; simp [smul_eq_mul]
private lemma sum_pow_contra {d e u₁ v₀ : ℕ} {f : α → ℕ} {g : β → ℕ} (hf : ∀ x, f x < d)
    (hg : ∀ y, g y < d) (u₂ : ℕ) (hv₀ : v₀ < d) (heq : u₁ + ∑ x, f x ^ e = u₂ + ∑ y, g y ^ e)
    (hu : u₁ + Fintype.card α * (v₀ - 1) ^ e < v₀ ^ e)
    (hl : ∀ v < d, v₀ < v → cnt f v = cnt g v) (hlt : cnt f v₀ < cnt g v₀) : False := by
  have hsp (h : ℕ → ℕ) : ∑ v ∈ range d, h v = ∑ v ∈ range v₀, h v + h v₀ +
      ∑ j ∈ range (d - (v₀ + 1)), h (v₀ + 1 + j) := by
    rw [← sum_range_succ, ← sum_range_add, show v₀ + 1 + (d - (v₀ + 1)) = d by omega]
  have hhi := sum_congr (s₁ := range (d - (v₀ + 1))) rfl fun j hj ↦ congrArg
    (· * (v₀ + 1 + j) ^ e) (hl (v₀ + 1 + j) (by have := mem_range.mp hj; omega) (by omega))
  have hlow : ∑ v ∈ range v₀, cnt f v * v ^ e ≤ Fintype.card α * (v₀ - 1) ^ e :=
    (sum_le_sum (g := fun v ↦ cnt f v * (v₀ - 1) ^ e) fun v hv ↦ Nat.mul_le_mul_left _ <|
      Nat.pow_le_pow_left (by have := mem_range.mp hv; omega) e).trans <| by
      rw [← sum_mul, ← sum_cnt_eq f hf]
      exact Nat.mul_le_mul_right _ (sum_le_sum_of_subset (range_mono hv₀.le))
  rw [sum_pow_cnt f hf, sum_pow_cnt g hg, hsp _, hsp _, hhi] at heq
  have := Nat.mul_le_mul_right (v₀ ^ e) hlt; rw [Nat.add_one_mul] at this; omega
private lemma sum_pow_cnt_eq_ge {l d k : ℕ} {r : α → ℕ} {s : β → ℕ} (hr : ∀ i, r i < d)
    (hs : ∀ j, s j < d) (w₁ w₂ : ℕ) (hpow : w₁ + ∑ i, r i ^ complNExp l d =
      w₂ + ∑ j, s j ^ complNExp l d) (hw₁ : ∀ v, k ≤ v → v < d →
      w₁ + Fintype.card α * (v - 1) ^ complNExp l d < v ^ complNExp l d) (hw₂ : ∀ v, k ≤ v →
      v < d → w₂ + Fintype.card β * (v - 1) ^ complNExp l d < v ^ complNExp l d) :
    ∀ v, k ≤ v → v < d → cnt r v = cnt s v := by
  let S := (range d).filter fun v ↦ k ≤ v ∧ cnt r v ≠ cnt s v
  by_contra hno; push Not at hno; rcases hno with ⟨v, hk, hd, hne⟩
  have hemp : S.Nonempty := ⟨v, mem_filter.mpr ⟨mem_range.mpr hd, hk, hne⟩⟩
  set v₀ := S.max' hemp; have hv₀ := mem_filter.mp (max'_mem S hemp); have hvd := mem_range.mp hv₀.1
  have hlg w hw (hlt : v₀ < w) : cnt r w = cnt s w := by_contra fun h ↦
    absurd (le_max' S w (mem_filter.mpr ⟨mem_range.mpr hw, by omega, h⟩)) (not_le_of_gt hlt)
  rcases Nat.lt_or_gt_of_ne hv₀.2.2 with hlt | hgt
  · exact sum_pow_contra hr hs w₂ hvd hpow (hw₁ v₀ hv₀.2.1 hvd) hlg hlt
  · exact sum_pow_contra hs hr w₁ hvd hpow.symm
      (hw₂ v₀ hv₀.2.1 hvd) (fun _ a b ↦ (hlg _ a b).symm) hgt
private lemma equiv_of_cnt_eq {d : ℕ} {f : α → ℕ} {g : β → ℕ} (hf : ∀ x, f x < d)
    (hg : ∀ y, g y < d) (hc : ∀ v < d, cnt f v = cnt g v) : ∃ e : α ≃ β, ∀ x, f x = g (e x) := by
  have hcnt v : Fintype.card {x : α // f x = v} = Fintype.card {y : β // g y = v} := by
    simp only [Fintype.card_subtype]; by_cases hvd : v < d; · exact hc v hvd
    · simp [filter_eq_empty_iff.mpr fun x _ ↦ ((hf x).trans_le (not_lt.mp hvd)).ne,
        filter_eq_empty_iff.mpr fun y _ ↦ ((hg y).trans_le (not_lt.mp hvd)).ne]
  let φ v := Classical.choice (Fintype.card_eq.mp (hcnt v))
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight φ).trans
    (Equiv.sigmaFiberEquiv g)), fun x ↦ ((φ (f x) ⟨x, rfl⟩).2).symm⟩
private lemma exists_equiv_of_sum_pow_eq (l d : ℕ) (hcard : Fintype.card α = Fintype.card β)
    (hl : Fintype.card α < l) {f : α → ℕ} {g : β → ℕ} (hf : ∀ x, f x < d) (hg : ∀ y, g y < d)
    (hsum : ∑ x : α, f x ^ complNExp l d = ∑ y : β, g y ^ complNExp l d) :
    ∃ e : α ≃ β, ∀ x : α, f x = g (e x) := by
  have hw {k : ℕ} (hk : k < l) v (hv1 : 1 ≤ v) (hvd : v < d) :
      k * (v - 1) ^ complNExp l d < v ^ complNExp l d := by
    rw [complNExp_def, max_eq_right (Nat.mul_pos (by omega) (by omega))]
    rcases eq_or_lt_of_le hv1 with rfl | hv2
    · simp [Nat.zero_pow (Nat.mul_pos (by omega) (by omega) : 1 ≤ d * l)]
    · exact (Nat.mul_le_mul_right _ hk.le).trans_lt (mul_pred_pow_lt Nat.lt_two_pow_self hv2 hvd.le)
  have hge1 := sum_pow_cnt_eq_ge hf hg 0 0 (by simpa using hsum)
    (fun v a b ↦ by simpa using hw hl v a b) (fun v a b ↦ by simpa using hw (hcard ▸ hl) v a b)
  refine equiv_of_cnt_eq hf hg fun v hvd ↦ if hv0 : v = 0 then ?_ else hge1 v (by omega) hvd
  have hsr := sum_cnt_eq f hf; have hss := sum_cnt_eq g hg
  rw [show d = (d - 1) + 1 by omega, sum_range_succ'] at hsr hss
  have := sum_congr (s₁ := range (d - 1)) rfl fun w hw ↦
    hge1 (w + 1) (by omega) (by have := mem_range.mp hw; omega)
  subst hv0; omega
end ComplNHelpers

theorem exists_perm_of_sum_pow_eq_complNExp {l d l' : ℕ} (hl : l' < l) {r s : Fin l' → ℕ}
    (hr : ∀ i, r i < d) (hs : ∀ i, s i < d)
    (hsum : ∑ i : Fin l', r i ^ complNExp l d = ∑ i : Fin l', s i ^ complNExp l d) :
    ∃ σ : Equiv.Perm (Fin l'), ∀ i : Fin l', r i = s (σ i) := by
  simpa using exists_equiv_of_sum_pow_eq l d rfl (by simpa using hl) hr hs hsum
/-- Power-sum multiset equality lemma (`lem-complN`). -/
theorem exists_perm_of_sum_pow_eq (l d : ℕ) : ∃ e : ℕ, 1 ≤ e ∧
    ∀ {l' : ℕ}, l' < l → ∀ {r s : Fin l' → ℕ}, (∀ i, r i < d) → (∀ i, s i < d) →
      ∑ i : Fin l', r i ^ e = ∑ i : Fin l', s i ^ e →
      ∃ σ : Equiv.Perm (Fin l'), ∀ i : Fin l', r i = s (σ i) :=
  ⟨complNExp l d, one_le_complNExp l d, fun {_} hl {_ _} hr hs hsum ↦
    exists_perm_of_sum_pow_eq_complNExp hl hr hs hsum⟩
private lemma sum_mul_pow_lt {b k : ℕ} (d : Fin k → ℕ) (hd : ∀ i, d i < b) :
    ∑ i : Fin k, d i * b ^ i.val < b ^ k := by
  simpa [finFunctionFinEquiv_apply] using (finFunctionFinEquiv fun i ↦ ⟨d i, hd i⟩).isLt
private lemma sum_mul_pow_inj {b k : ℕ} {d₁ d₂ : Fin k → ℕ} (h₁ : ∀ i, d₁ i < b)
    (h₂ : ∀ i, d₂ i < b) (h : ∑ i : Fin k, d₁ i * b ^ i.val = ∑ i : Fin k, d₂ i * b ^ i.val) :
    d₁ = d₂ := funext fun i ↦ congrArg Fin.val (congrFun (finFunctionFinEquiv.injective (Fin.ext (by
  simpa [finFunctionFinEquiv_apply] using h) :
    finFunctionFinEquiv (fun j ↦ ⟨d₁ j, h₁ j⟩) = finFunctionFinEquiv fun j ↦ ⟨d₂ j, h₂ j⟩)) i)

/-! ### Characteristic formulas (`natThetaRaw`, `natChiRaw` and repaired `natTheta`, `natChi`) -/

section NNFBuilders
variable {L : Language.{u, v}} {n m : ℕ} {A : Type*} [Fintype A] (π : Interp L A ℕ) (a : Fin n → A)
private noncomputable def nnfSum : ∀ k, (Fin k → NNFFormula L n) → NNFFormula L n
  | 0, _ => .falsum | k + 1, f => .disj (f 0) (nnfSum k (f ∘ Fin.succ))
private lemma qr_nnfSum_le : ∀ k (f : Fin k → NNFFormula L n),
    (∀ i, (f i).qr ≤ m) → (nnfSum k f).qr ≤ m
  | 0, _, _ => by simp [nnfSum]
  | _ + 1, _, h => (NNFFormula.qr_disj _ _).trans_le (max_le (h 0) (qr_nnfSum_le _ _ (h ·.succ)))
private lemma evalFin_nnfSum : ∀ k (f : Fin k → NNFFormula L n),
    π.evalFin (nnfSum k f) a = ∑ i : Fin k, π.evalFin (f i) a
  | 0, _ => by simp [nnfSum] | k + 1, f => by simp [nnfSum, Fin.sum_univ_succ, evalFin_nnfSum k]
private def nnfMul : ∀ k, (Fin k → NNFFormula L n) → NNFFormula L n
  | 0, _ => .verum | k + 1, f => .conj (f 0) (nnfMul k (f ∘ Fin.succ))
private lemma qr_nnfMul_le : ∀ k (f : Fin k → NNFFormula L n),
    (∀ i, (f i).qr ≤ m) → (nnfMul k f).qr ≤ m
  | 0, _, _ => by simp [nnfMul]
  | _ + 1, _, h => (NNFFormula.qr_conj _ _).trans_le (max_le (h 0) (qr_nnfMul_le _ _ (h ·.succ)))
private lemma evalFin_nnfMul : ∀ k (f : Fin k → NNFFormula L n),
    π.evalFin (nnfMul k f) a = ∏ i : Fin k, π.evalFin (f i) a
  | 0, _ => by simp [nnfMul] | k + 1, f => by simp [nnfMul, Fin.prod_univ_succ, evalFin_nnfMul k]
private noncomputable abbrev nnfScale (k : ℕ) (φ : NNFFormula L n) := nnfSum k fun _ ↦ φ
private abbrev nnfPow (φ : NNFFormula L n) (e : ℕ) := nnfMul e fun _ ↦ φ
end NNFBuilders

private lemma lit_map_mk {L : Language.{u, v}} {A B : Type*} (σ : A → B) (l : InstLiteral L A) :
    l.map σ = ⟨l.arity, l.rel, l.pos, σ ∘ l.args⟩ := rfl
private lemma lit_neg_mk {L : Language.{u, v}} {A : Type*} (l : InstLiteral L A) :
    l.neg = ⟨l.arity, l.rel, !l.pos, l.args⟩ := rfl
private def natParams (c₁ c₂ N₀ : ℕ) : ℕ → ℕ × ℕ
  | 0 => let d₀ := c₁ ^ (N₀ + 1); (d₀, complNExp (max c₂ 4) d₀)
  | i + 1 => let p := natParams c₁ c₂ N₀ i; let d := c₂ * p.1 ^ p.2; (d, complNExp (max c₂ 4) d)
/-- Upper bound `d_i` used to pick exponents in `ϑ^m` and `χ^m`. -/
def natBound (c₁ c₂ N₀ i : ℕ) : ℕ := (natParams c₁ c₂ N₀ i).1
/-- Exponent `e_i` from `lem-complN` used in `ϑ^{i+1}` and `χ^i`. -/
def natExp (c₁ c₂ N₀ i : ℕ) : ℕ := (natParams c₁ c₂ N₀ i).2
theorem natBound_zero (c₁ c₂ N₀ : ℕ) : natBound c₁ c₂ N₀ 0 = c₁ ^ (N₀ + 1) := by rfl
theorem natBound_succ (c₁ c₂ N₀ i : ℕ) :
    natBound c₁ c₂ N₀ (i + 1) = c₂ * natBound c₁ c₂ N₀ i ^ natExp c₁ c₂ N₀ i := by rfl
theorem natExp_def (c₁ c₂ N₀ i : ℕ) :
    natExp c₁ c₂ N₀ i = complNExp (max c₂ 4) (natBound c₁ c₂ N₀ i) := by cases i <;> rfl
theorem one_le_natExp (c₁ c₂ N₀ i : ℕ) : 1 ≤ natExp c₁ c₂ N₀ i :=
  natExp_def c₁ c₂ N₀ i ▸ one_le_complNExp _ _
theorem one_le_natBound {c₁ c₂ : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (N₀ : ℕ) :
    ∀ i, 1 ≤ natBound c₁ c₂ N₀ i
  | 0 => one_le_pow₀ hc₁
  | i + 1 => Nat.succ_le_of_lt (Nat.mul_pos hc₂ (one_le_pow₀ (one_le_natBound hc₁ hc₂ N₀ i)))
theorem le_natBound_succ {c₁ c₂ : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (N₀ i : ℕ) :
    c₂ ≤ natBound c₁ c₂ N₀ (i + 1) :=
  natBound_succ c₁ c₂ N₀ i ▸ Nat.le_mul_of_pos_right c₂ (one_le_pow₀ (one_le_natBound hc₁ hc₂ N₀ i))

section Formulas
variable (L : Language.{u, v}) [Finite (Σ k, L.Relations k)]
/-- Number of instantiated relational literals over `Fin n`. -/
noncomputable def natLitCount (n : ℕ) : ℕ :=
  let _ := Fintype.ofFinite (InstLiteral L (Fin n)); Fintype.card (InstLiteral L (Fin n))
private noncomputable def natLitEnum (n : ℕ) : Fin (natLitCount L n) ≃ InstLiteral L (Fin n) :=
  let _ := Fintype.ofFinite (InstLiteral L (Fin n)); (Fintype.equivFin _).symm
private lemma natLitCount_mono {n N : ℕ} (hn : n ≤ N) : natLitCount L n ≤ natLitCount L N := by
  classical let _ := Fintype.ofFinite (InstLiteral L (Fin n))
  let _ := Fintype.ofFinite (InstLiteral L (Fin N))
  refine Fintype.card_le_of_injective (InstLiteral.map (Fin.castLE hn)) fun x y h ↦ ?_
  rcases x with ⟨_, _, _, _⟩; rcases y with ⟨_, _, _, _⟩
  simp only [lit_map_mk, InstLiteral.mk.injEq] at h
  rcases h with ⟨rfl, hr, rfl, ha⟩; cases hr; exact congrArg (InstLiteral.mk _ _ _)
    (funext fun i ↦ Fin.castLE_injective hn (congrFun (eq_of_heq ha) i))
private noncomputable def natThetaRawAux (c₁ c₂ N : ℕ) : (m n : ℕ) → NNFFormula L n
  | 0, n => nnfSum (natLitCount L n) fun i ↦ nnfScale (c₁ ^ i.val) (.lit (natLitEnum L n i))
  | m + 1, n => .ex (nnfPow (.conj (nnfMul n fun i ↦ .ne (Fin.last n) i.castSucc)
      (natThetaRawAux c₁ c₂ N m (n + 1))) (natExp c₁ c₂ (natLitCount L N) m))
/-- Unmodified auxiliary formula `ϑ_{\bar{c}}^m(x̄)` from the paper. -/
noncomputable def natThetaRaw (c₁ c₂ m n : ℕ) : NNFFormula L n := natThetaRawAux L c₁ c₂ (n + m) m n
/-- Unmodified characteristic formula `χ_{\bar{c}}^m(x̄)` from the paper. -/
noncomputable def natChiRaw (c₁ c₂ : ℕ) : (m n : ℕ) → NNFFormula L n
  | 0, n => natThetaRaw L c₁ c₂ 0 n
  | m + 1, n => nnfPow (.disj (.ex (.eq 0 0)) (.disj (.ex (.eq 0 0))
      (natThetaRaw L c₁ c₂ (m + 1) n))) (natExp c₁ c₂ (natLitCount L (n + (m + 1))) (m + 1))
private lemma qr_natThetaRawAux_le (c₁ c₂ N : ℕ) : ∀ m n : ℕ, (natThetaRawAux L c₁ c₂ N m n).qr ≤ m
  | 0, _ => qr_nnfSum_le _ _ fun _ ↦ qr_nnfSum_le _ _ fun _ ↦ by simp
  | m + 1, n => (NNFFormula.qr_ex _).trans_le <| Nat.succ_le_succ <| qr_nnfMul_le _ _ fun _ ↦
      (NNFFormula.qr_conj _ _).trans_le (max_le (qr_nnfMul_le _ _ fun _ ↦ by simp)
        (qr_natThetaRawAux_le c₁ c₂ N m (n + 1)))
theorem qr_natChiRaw_le (c₁ c₂ m n : ℕ) : (natChiRaw L c₁ c₂ m n).qr ≤ m := by
  cases m with | zero => exact qr_natThetaRawAux_le L c₁ c₂ (n + 0) 0 n | succ m =>
    refine qr_nnfMul_le _ _ fun _ ↦ ?_; simp only [NNFFormula.qr_disj, NNFFormula.qr_ex,
      NNFFormula.qr_eq]; exact max_le (by omega) (max_le (by omega)
      (qr_natThetaRawAux_le L c₁ c₂ _ (m + 1) n))
private noncomputable def natAtomFormula (n : ℕ) (i : Fin (natLitCount L n + n * n)) :
    NNFFormula L n := match finSumFinEquiv.symm i with
  | .inl j => .lit (natLitEnum L n j) | .inr p => let pq := finProdFinEquiv.symm p; .eq pq.1 pq.2
private noncomputable def natThetaAux (c₁ c₂ N : ℕ) : (m n : ℕ) → NNFFormula L n
  | 0, n => nnfSum (natLitCount L n + n * n) fun i ↦
      nnfScale (max c₁ 2 ^ i.val) (natAtomFormula L n i)
  | m + 1, n => .ex (nnfPow (natThetaAux c₁ c₂ N m (n + 1))
      (natExp (max c₁ 2) c₂ (natLitCount L N + N * N) m))
/-- Repaired auxiliary formula `ϑ_{\bar{c}}^m(x̄)` encoding relational and equality atoms. -/
noncomputable def natTheta (c₁ c₂ m n : ℕ) : NNFFormula L n := natThetaAux L c₁ c₂ (n + m) m n
/-- Repaired characteristic formula `χ_{\bar{c}}^m(x̄)` placing `e_m` on each disjunct. -/
noncomputable def natChi (c₁ c₂ : ℕ) : (m n : ℕ) → NNFFormula L n
  | 0, n => natTheta L c₁ c₂ 0 n
  | m + 1, n =>
    let N := n + (m + 1); let e := natExp (max c₁ 2) c₂ (natLitCount L N + N * N) (m + 1)
    .disj (nnfPow (.ex (.eq 0 0)) e)
      (.disj (nnfPow (.ex (.eq 0 0)) e) (nnfPow (natTheta L c₁ c₂ (m + 1) n) e))
private lemma qr_natThetaAux_le (c₁ c₂ N : ℕ) : ∀ m n : ℕ, (natThetaAux L c₁ c₂ N m n).qr ≤ m
  | 0, _ => qr_nnfSum_le _ _ fun i ↦ qr_nnfSum_le _ _ fun _ ↦
      (by dsimp only [natAtomFormula]; cases finSumFinEquiv.symm i <;> simp)
  | m + 1, n => (NNFFormula.qr_ex _).trans_le <| Nat.succ_le_succ <|
      qr_nnfMul_le _ _ fun _ ↦ qr_natThetaAux_le c₁ c₂ N m (n + 1)
theorem qr_natChi_le (c₁ c₂ m n : ℕ) : (natChi L c₁ c₂ m n).qr ≤ m := by
  cases m with | zero => exact qr_natThetaAux_le L c₁ c₂ (n + 0) 0 n | succ m =>
    simp only [natChi, natTheta, NNFFormula.qr_disj]; exact max_le (qr_nnfMul_le _ _ fun _ ↦ by
      simp) (max_le (qr_nnfMul_le _ _ fun _ ↦ by simp) (qr_nnfMul_le _ _ fun _ ↦
        qr_natThetaAux_le L c₁ c₂ _ (m + 1) n))
end Formulas

/-! ### Erratum counterexamples for `natChiRaw` -/

private abbrev img {C : Type*} [DecidableEq C] {n : ℕ} (a : Fin n → C) := univ.image a
private abbrev rem {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ} (a : Fin n → C) := univ \ img a
private noncomputable def monInterp {A : Type*} (rVal : A → ℕ) : Interp monadicLang A ℕ where
  val l := match l.arity, l.rel, l.args with | 1, (), args => if l.pos then rVal (args 0) else 0
private lemma monInterp_spec {A : Type*} [Nonempty A] {rVal : A → ℕ} {c : ℕ}
    (h0 : ∀ x, rVal x ≠ 0) (hc : ∀ x, rVal x < c) :
    (monInterp rVal).IsModelDefining ∧ ∀ l, monInterp rVal l < c :=
  ⟨Interp.isModelDefining_iff.mpr fun ⟨k, r, p, a⟩ ↦ match k, r with
    | 1, () => by rw [lit_neg_mk]; cases p <;> simp [monInterp, h0 (a 0)],
   fun ⟨k, r, p, _⟩ ↦ match k, r with
    | 1, () => by cases p <;> simp [monInterp, hc, Nat.zero_lt_of_lt (hc (Classical.arbitrary A))]⟩
private lemma not_bg_of_wit {L : Language.{u, v}} {A B : Type*} [Fintype A] [Fintype B]
    {πA : Interp L A ℕ} {πB : Interp L B ℕ} (m : ℕ) {n : ℕ} {a : Fin n → A} {b : Fin n → B}
    (φ : NNFFormula L n) (hqr : φ.qr ≤ m) (hne : πA.evalFin φ a ≠ πB.evalFin φ b) :
    ¬ BGWin m πA a πB b ∧ ¬ Interp.RankEquivFin m πA a πB b :=
  let h hr := hne ((Interp.rankEquivFin_def m πA a πB b).mp hr φ hqr); ⟨mt BGWin.rankEquivFin h, h⟩
private lemma sdiff_snoc {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ} (a : Fin n → A) (x : A) :
    rem (Fin.snoc a x) = (rem a).erase x := by
  ext z; simp only [rem, img, mem_sdiff, mem_univ, mem_image, true_and, mem_erase, ne_eq]
  refine ⟨fun h ↦ ⟨fun e ↦ h ⟨Fin.last n, by simpa using e.symm⟩,
    fun ⟨i, e⟩ ↦ h ⟨i.castSucc, by simpa using e⟩⟩, fun ⟨hx, ha⟩ ⟨j, hj⟩ ↦ ?_⟩
  cases j using Fin.lastCases; exacts [hx (by simpa using hj.symm), ha ⟨_, by simpa using hj⟩]
section
variable {L : Language.{u, v}} [Finite (Σ k, L.Relations k)] {A : Type*} [Fintype A]
private lemma eval_chiRaw_succ (π : Interp L A ℕ) (c₁ c₂ m n : ℕ) (a : Fin n → A) :
    π.evalFin (natChiRaw L c₁ c₂ (m + 1) n) a = (2 * Fintype.card A + π.evalFin
      (natThetaRaw L c₁ c₂ (m + 1) n) a) ^ natExp c₁ c₂ (natLitCount L (n + (m + 1))) (m + 1) :=
  by simp [natChiRaw, evalFin_nnfMul, two_mul, add_assoc]
variable [DecidableEq A]
private noncomputable abbrev rawStep (π : Interp L A ℕ) (c₁ c₂ N m n : ℕ) (c : Fin n → A)
    (z : A) : ℕ :=
  (if z ∈ img c then 0 else 1) * π.evalFin (natThetaRawAux L c₁ c₂ N m (n + 1)) (Fin.snoc c z)
private lemma eval_rawAux_succ (π : Interp L A ℕ) (c₁ c₂ N m n : ℕ) (a : Fin n → A) :
    π.evalFin (natThetaRawAux L c₁ c₂ N (m + 1) n) a =
      ∑ x : A, rawStep π c₁ c₂ N m n a x ^ natExp c₁ c₂ (natLitCount L N) m := by
  simp only [natThetaRawAux, Interp.evalFin_ex, evalFin_nnfMul, prod_const, card_univ,
    Fintype.card_fin, Interp.evalFin_conj, Interp.evalFin_ne]
  refine sum_congr rfl fun x _ ↦ congrArg (· ^ _) (congrArg (· * _) ?_)
  by_cases hx : x ∈ img a
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hx; simp [hx, prod_eq_zero (mem_univ i)]
  · simp [hx, fun i ↦ show x ≠ a i from fun h ↦ hx (mem_image.mpr ⟨i, mem_univ _, h.symm⟩)]
private lemma rawAux_zero_of_card_lt {π : Interp L A ℕ} (c₁ c₂ N : ℕ) :
    ∀ {k n : ℕ} {a : Fin n → A}, (rem a).card < k → π.evalFin (natThetaRawAux L c₁ c₂ N k n) a = 0
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | k + 1, n, a, hk => by
    rw [eval_rawAux_succ]; refine sum_eq_zero fun x _ ↦ ?_
    have h0 : 0 ^ natExp c₁ c₂ (natLitCount L N) k = 0 := Nat.zero_pow (one_le_natExp _ _ _ _)
    by_cases hx : x ∈ img a; · simp [rawStep, hx, h0]
    · have hm : x ∈ rem a := mem_sdiff.mpr ⟨mem_univ _, hx⟩
      have hc : (rem (Fin.snoc a x)).card < k := by
        rw [sdiff_snoc, card_erase_of_mem hm]; have := card_pos.mpr ⟨x, hm⟩; omega
      simp [rawStep, hx, rawAux_zero_of_card_lt c₁ c₂ N hc, h0]
end

/-- **Erratum Counterexample 1**: for `n = 2, m = 0`, `natChiRaw` omits equality literals. -/
theorem natChiRaw_counterexample_zero :
    ∃ (π : Interp monadicLang (Fin 2) ℕ) (a b : Fin 2 → Fin 2),
      π.IsModelDefining ∧ (∀ l, π l < 2) ∧ Fintype.card (Fin 2) < 3 ∧
      π.evalFin (natChiRaw monadicLang 2 3 0 2) a = π.evalFin (natChiRaw monadicLang 2 3 0 2) b ∧
      ¬ BGWin 0 π a π b ∧ ¬ Interp.RankEquivFin 0 π a π b := by
  let π := monInterp (A := Fin 2) fun _ ↦ 1
  have hs := monInterp_spec (rVal := fun _ : Fin 2 ↦ 1) (c := 2) (by decide) (by decide)
  have hn := not_bg_of_wit 0 (πA := π) (πB := π) (a := ![0, 0]) (b := ![0, 1]) (.eq 0 1)
    (by simp) (by simp)
  refine ⟨π, ![0, 0], ![0, 1], hs.1, hs.2, by simp, ?_, hn.1, hn.2⟩
  simp only [natChiRaw, natThetaRaw, natThetaRawAux, evalFin_nnfSum, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, Interp.evalFin_lit]
  exact sum_congr rfl fun i _ ↦ match natLitEnum monadicLang 2 i with
    | ⟨1, (), _, _⟩ => by simp [π, monInterp, lit_map_mk]

/-- **Erratum Counterexample 2**: for `n = 4` and any `m ≥ 1`, `natChiRaw` fails on `Fin 3`. -/
theorem natChiRaw_counterexample_succ (m : ℕ) (hm : 1 ≤ m) :
    ∃ (π : Interp monadicLang (Fin 3) ℕ) (a b : Fin 4 → Fin 3),
      π.IsModelDefining ∧ (∀ l, π l < 2) ∧ Fintype.card (Fin 3) < 4 ∧
      π.evalFin (natChiRaw monadicLang 2 4 m 4) a = π.evalFin (natChiRaw monadicLang 2 4 m 4) b ∧
      ¬ BGWin m π a π b ∧ ¬ Interp.RankEquivFin m π a π b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let π := monInterp (A := Fin 3) fun _ ↦ 1
  let a : Fin 4 → Fin 3 := ![0, 0, 1, 2]; let b : Fin 4 → Fin 3 := ![0, 1, 1, 2]
  have hs := monInterp_spec (rVal := fun _ : Fin 3 ↦ 1) (c := 2) (by decide) (by decide)
  have hn := not_bg_of_wit (k + 1) (πA := π) (πB := π) (a := a) (b := b) (.eq 0 1) (by simp)
    (by simp [a, b])
  refine ⟨π, a, b, hs.1, hs.2, by simp, ?_, hn.1, hn.2⟩
  rw [eval_chiRaw_succ, eval_chiRaw_succ, natThetaRaw,
    rawAux_zero_of_card_lt 2 4 _ (by rw [show rem a = ∅ by decide]; simp),
    rawAux_zero_of_card_lt 2 4 _ (by rw [show rem b = ∅ by decide]; simp)]

/-- **Erratum Counterexample 3**: even on sentences (`n = 0`), `natChiRaw` fails when `|A| < m`. -/
theorem natChiRaw_counterexample_sentence :
    ∃ (πA πB : Interp monadicLang (Fin 1) ℕ),
      πA.IsModelDefining ∧ πB.IsModelDefining ∧ (∀ l, πA l < 3) ∧ (∀ l, πB l < 3) ∧
      Fintype.card (Fin 1) < 3 ∧
      πA.evalFin (natChiRaw monadicLang 3 3 2 0) Fin.elim0 =
        πB.evalFin (natChiRaw monadicLang 3 3 2 0) Fin.elim0 ∧
      ¬ BGWin 2 πA Fin.elim0 πB Fin.elim0 ∧ ¬ Interp.RankEquivFin 2 πA Fin.elim0 πB Fin.elim0 := by
  let πA := monInterp (A := Fin 1) ![1]; let πB := monInterp (A := Fin 1) ![2]
  have sA := monInterp_spec (rVal := (![1] : Fin 1 → ℕ)) (c := 3) (by decide) (by decide)
  have sB := monInterp_spec (rVal := (![2] : Fin 1 → ℕ)) (c := 3) (by decide) (by decide)
  have hz (π : Interp monadicLang (Fin 1) ℕ) :
      π.evalFin (natThetaRaw monadicLang 3 3 2 0) Fin.elim0 = 0 := by
    rw [natThetaRaw, eval_rawAux_succ, Fin.sum_univ_one, rawStep, rawAux_zero_of_card_lt (π := π)
      3 3 2 (by decide), mul_zero, Nat.zero_pow (one_le_natExp 3 3 (natLitCount monadicLang 2) 1)]
  have hn := not_bg_of_wit 2 (πA := πA) (πB := πB) (a := Fin.elim0) (b := Fin.elim0)
    (.ex (.lit ⟨1, (), true, fun _ ↦ 0⟩)) (by simp) (by simp [lit_map_mk, πA, πB, monInterp])
  refine ⟨πA, πB, sA.1, sB.1, sA.2, sB.2, by simp, ?_, hn.1, hn.2⟩
  rw [eval_chiRaw_succ, eval_chiRaw_succ, hz πA, hz πB]

/-- **Erratum Counterexample 4**: even assuming `a_i = a_j ↔ b_i = b_j`, `natChiRaw` fails when
`m > |A \ range a|`. -/
theorem natChiRaw_counterexample_localEq :
    ∃ (πA πB : Interp monadicLang (Fin 2) ℕ) (a : Fin 2 → Fin 2),
      πA.IsModelDefining ∧ πB.IsModelDefining ∧ (∀ l, πA l < 3) ∧ (∀ l, πB l < 3) ∧
      Fintype.card (Fin 2) < 3 ∧
      πA.evalFin (natChiRaw monadicLang 3 3 1 2) a =
        πB.evalFin (natChiRaw monadicLang 3 3 1 2) a ∧
      ¬ BGWin 1 πA a πB a ∧ ¬ Interp.RankEquivFin 1 πA a πB a := by
  let πA := monInterp (A := Fin 2) ![1, 1]; let πB := monInterp (A := Fin 2) ![2, 1]
  have sA := monInterp_spec (rVal := (![1, 1] : Fin 2 → ℕ)) (c := 3) (by decide) (by decide)
  have sB := monInterp_spec (rVal := (![2, 1] : Fin 2 → ℕ)) (c := 3) (by decide) (by decide)
  let a : Fin 2 → Fin 2 := ![0, 1]
  have hn := not_bg_of_wit 1 (πA := πA) (πB := πB) (a := a) (b := a)
    (.lit ⟨1, (), true, fun _ ↦ 0⟩) (by simp) (by simp [lit_map_mk, πA, πB, a, monInterp])
  refine ⟨πA, πB, a, sA.1, sB.1, sA.2, sB.2, by simp, ?_, hn.1, hn.2⟩
  rw [eval_chiRaw_succ, eval_chiRaw_succ, natThetaRaw, rawAux_zero_of_card_lt 3 3 3 (by decide),
    rawAux_zero_of_card_lt 3 3 3 (by decide)]

/-- **Erratum Counterexample 5**: placing `e_m` outside `χ^m` fails to enforce `|A| = |B|`. -/
theorem natChiRaw_counterexample_cardNe :
    let L : Language.{0, 0} := { Functions := fun _ ↦ Empty, Relations | 0 => Unit | _ => Empty }
    let _instF : Finite (Σ k, L.Relations k) := Finite.of_equiv Unit
      ⟨fun _ ↦ ⟨0, ()⟩, fun _ ↦ (), fun _ ↦ rfl, fun ⟨k, r⟩ ↦ match k, r with | 0, () => rfl⟩
    let a : Fin 4 → Fin 4 := ![0, 1, 2, 3]; let b : Fin 4 → Fin 3 := ![0, 0, 0, 0]
    ∃ (πA : Interp L (Fin 4) ℕ) (πB : Interp L (Fin 3) ℕ),
      πA.IsModelDefining ∧ πB.IsModelDefining ∧ (∀ l, πA l < 2) ∧ (∀ l, πB l < 2) ∧
      Fintype.card (Fin 4) < 5 ∧ Fintype.card (Fin 3) < 5 ∧
      Fintype.card (Fin 4) ≠ Fintype.card (Fin 3) ∧
      πA.evalFin (natChiRaw L 2 5 1 4) a = πB.evalFin (natChiRaw L 2 5 1 4) b := by
  intro L _instF a b
  have hpos0 : 0 < natLitCount L 5 := by
    let _ := Fintype.ofFinite (InstLiteral L (Fin 5))
    exact Fintype.card_pos_iff.mpr ⟨⟨0, (), true, Fin.elim0⟩⟩
  let p₀ := (natLitEnum L 5 ⟨0, hpos0⟩).pos
  let mkP (A : Type) : Interp L A ℕ := ⟨fun l ↦ if l.pos = p₀ then 1 else 0⟩
  have hmd (A : Type) : (mkP A).IsModelDefining := Interp.isModelDefining_iff.mpr fun l ↦ by
    cases l.pos <;> cases p₀ <;> simp [mkP]
  refine ⟨mkP _, mkP _, hmd _, hmd _, fun _ ↦ by simp [mkP]; split_ifs <;> omega,
    fun _ ↦ by simp [mkP]; split_ifs <;> omega, by simp, by simp, by decide, ?_⟩
  have hpinj {l₁ l₂ : InstLiteral L (Fin 5)} (hp : l₁.pos = l₂.pos) : l₁ = l₂ := by
    rcases l₁ with ⟨k₁, r₁, _, a₁⟩; rcases l₂ with ⟨k₂, r₂, _, a₂⟩
    match k₁, r₁, k₂, r₂ with | 0, (), 0, () => cases hp; simp [Subsingleton.elim a₁ a₂]
  have hθ0B (x : Fin 3) :
      (mkP (Fin 3)).evalFin (natThetaRawAux L 2 5 5 0 5) (Fin.snoc b x) = 1 := by
    simp only [natThetaRawAux, evalFin_nnfSum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      Interp.evalFin_lit]
    rw [sum_eq_single ⟨0, hpos0⟩ (fun j _ hj ↦ by
      have hne : (natLitEnum L 5 j).pos ≠ p₀ := fun h ↦ hj ((natLitEnum L 5).injective (hpinj h))
      simp [mkP, lit_map_mk, hne]) (by simp)]; simp [mkP, lit_map_mk, p₀]
  rw [eval_chiRaw_succ, eval_chiRaw_succ, natThetaRaw, rawAux_zero_of_card_lt 2 5 5 (by decide),
    eval_rawAux_succ]
  have hm : ∀ x : Fin 3, x ∈ img b ↔ x = 0 := by decide
  simp [rawStep, Fin.sum_univ_three, hm, show (4 : ℕ) + 1 = 5 from rfl, hθ0B,
    Nat.ne_of_gt (one_le_natExp 2 5 (natLitCount L 5) 0)]

/-! ### Unconditional repaired `thm-complN` -/

private lemma tfae_of_evalFin_imp {L : Language.{u, v}} {A B S : Type*} [Fintype A] [Fintype B]
    [CommSemiring S] {πA : Interp L A S} {πB : Interp L B S} {m n : ℕ} {a : Fin n → A}
    {b : Fin n → B} (φ : NNFFormula L n) (hqr : φ.qr ≤ m)
    (h21 : πA.evalFin φ a = πB.evalFin φ b → BGWin m πA a πB b) :
    (BGWin m πA a πB b ↔ πA.evalFin φ a = πB.evalFin φ b) ∧
      (πA.evalFin φ a = πB.evalFin φ b ↔ Interp.RankEquivFin m πA a πB b) :=
  let h32 h := (Interp.rankEquivFin_def m πA a πB b).mp h φ hqr
  ⟨⟨fun hw ↦ h32 hw.rankEquivFin, h21⟩, ⟨fun h ↦ (h21 h).rankEquivFin, h32⟩⟩
section ThetaHelpers
variable {L : Language.{u, v}} [Finite (Σ k, L.Relations k)] {A B : Type*} [Fintype A] [Fintype B]
private lemma atom_lt {π : Interp L A ℕ} {c₁ n : ℕ} (hπ : ∀ l, π l < c₁) (a : Fin n → A)
    (i : Fin (natLitCount L n + n * n)) : π.evalFin (natAtomFormula L n i) a < max c₁ 2 := by
  dsimp only [natAtomFormula]; cases finSumFinEquiv.symm i with
  | inl _ => simp only [Interp.evalFin_lit]; exact (hπ _).trans_le (le_max_left c₁ 2)
  | inr _ => simp only [Interp.evalFin_eq]; split_ifs <;> omega
private lemma thetaAux_lt {π : Interp L A ℕ} {c₁ c₂ N : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hπ : ∀ l, π l < c₁) (hA : Fintype.card A < c₂) : ∀ {m n : ℕ}, n + m ≤ N → ∀ a : Fin n → A,
      π.evalFin (natThetaAux L c₁ c₂ N m n) a < natBound (max c₁ 2) c₂ (natLitCount L N + N * N) m
  | 0, n, _, a => by
    rw [natBound_zero]; refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by omega)
      ((Nat.add_le_add (natLitCount_mono L (by omega))
        (Nat.mul_le_mul (by omega) (by omega))).trans (Nat.le_succ _)))
    simp only [natThetaAux, evalFin_nnfSum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    simpa [mul_comm] using sum_mul_pow_lt _ (atom_lt hπ a)
  | m + 1, n, _, a => by
    set N₀ := natLitCount L N + N * N; simp only [natThetaAux, Interp.evalFin_ex, evalFin_nnfMul,
      prod_const, card_univ, Fintype.card_fin]; rw [natBound_succ]
    exact lt_of_le_of_lt ((sum_le_sum fun x _ ↦ Nat.pow_le_pow_left
      (thetaAux_lt hc₁ hc₂ hπ hA (by omega) _).le _).trans (by simp [sum_const, N₀]))
      (Nat.mul_lt_mul_of_pos_right hA (pow_pos (one_le_natBound (by omega) hc₂ N₀ m) _))
private lemma bgWin_thetaAux [Nonempty A] {πA : Interp L A ℕ} {πB : Interp L B ℕ} {c₁ c₂ N : ℕ}
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hπA : ∀ l, πA l < c₁) (hπB : ∀ l, πB l < c₁)
    (hA : Fintype.card A < c₂) (hB : Fintype.card B < c₂) : ∀ {m n : ℕ}, n + m ≤ N →
    ∀ {a : Fin n → A} {b : Fin n → B}, (m = 0 ∨ Fintype.card A = Fintype.card B) →
    πA.evalFin (natThetaAux L c₁ c₂ N m n) a = πB.evalFin (natThetaAux L c₁ c₂ N m n) b →
    BGWin m πA a πB b
  | 0, n, _, a, b, _, heq => by classical
    simp only [natThetaAux, evalFin_nnfSum, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul] at heq
    have hd := sum_mul_pow_inj (b := max c₁ 2) (atom_lt hπA a) (atom_lt hπB b)
      (by simpa [mul_comm] using heq)
    rw [bgWin_zero, Interp.localIso_iff]; refine ⟨fun i j ↦ ?_, fun l ↦ ?_⟩
    · have h := congrFun hd (finSumFinEquiv (.inr (finProdFinEquiv (i, j))))
      simp only [natAtomFormula, Equiv.symm_apply_apply, Interp.evalFin_eq] at h
      split_ifs at h <;> simp_all
    · simpa [natAtomFormula] using congrFun hd (finSumFinEquiv (.inl ((natLitEnum L n).symm l)))
  | m + 1, n, _, a, b, hcard, heq => by
    have hc : Fintype.card A = Fintype.card B := hcard.resolve_left (by omega)
    simp only [natThetaAux, Interp.evalFin_ex, evalFin_nnfMul, prod_const, card_univ,
      Fintype.card_fin, natExp_def] at heq
    obtain ⟨e, he⟩ := exists_equiv_of_sum_pow_eq (max c₂ 4)
      (natBound (max c₁ 2) c₂ (natLitCount L N + N * N) m) hc (lt_of_lt_of_le hA (le_max_left _ _))
      (fun _ ↦ thetaAux_lt hc₁ hc₂ hπA hA (by omega) _)
      (fun _ ↦ thetaAux_lt hc₁ hc₂ hπB hB (by omega) _) heq
    have hs (x : A) := bgWin_thetaAux hc₁ hc₂ hπA hπB hA hB (by omega) (Or.inr hc) (he x)
    rw [bgWin_succ]; exact ⟨(hs (Classical.arbitrary A)).localIso.of_snoc, e, hs⟩
end ThetaHelpers

/-- Unconditionally repaired `thm-complN`: `BG_m`, `natChi`, and `≡_m` coincide for all
`n, m : ℕ` and tuples `a, b` when `1 ≤ c₁` and `1 ≤ c₂`. -/
theorem thm_complN {L : Language.{u, v}} [Finite (Σ k, L.Relations k)]
    {A : Type w} {B : Type w'} [Fintype A] [Fintype B] [Nonempty A]
    {πA : Interp L A ℕ} {πB : Interp L B ℕ} {c₁ c₂ m n : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hπA : ∀ l, πA l < c₁) (hπB : ∀ l, πB l < c₁) (hA : Fintype.card A < c₂)
    (hB : Fintype.card B < c₂) (a : Fin n → A) (b : Fin n → B) :
    (BGWin m πA a πB b ↔ πA.evalFin (natChi L c₁ c₂ m n) a = πB.evalFin (natChi L c₁ c₂ m n) b) ∧
      (πA.evalFin (natChi L c₁ c₂ m n) a = πB.evalFin (natChi L c₁ c₂ m n) b ↔
        Interp.RankEquivFin m πA a πB b) := by
  refine tfae_of_evalFin_imp _ (qr_natChi_le L c₁ c₂ m n) fun heq ↦ ?_
  cases m with
  | zero => exact bgWin_thetaAux hc₁ hc₂ hπA hπB hA hB le_rfl (Or.inl rfl) heq
  | succ m =>
    set N := n + (m + 1); set N₀ := natLitCount L N + N * N
    set d := natBound (max c₁ 2) c₂ N₀ (m + 1); set e := natExp (max c₁ 2) c₂ N₀ (m + 1)
    simp only [natChi, Interp.evalFin_disj, evalFin_nnfMul, Interp.evalFin_ex, Interp.evalFin_eq,
      ite_true, sum_const, prod_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at heq
    let r := ![Fintype.card A, Fintype.card A, πA.evalFin (natTheta L c₁ c₂ (m + 1) n) a]
    let s := ![Fintype.card B, Fintype.card B, πB.evalFin (natTheta L c₁ c₂ (m + 1) n) b]
    have hcd : c₂ ≤ d := le_natBound_succ (by omega) hc₂ N₀ m
    obtain ⟨σ, hσ⟩ := exists_perm_of_sum_pow_eq_complNExp (d := d) (r := r) (s := s)
      (by omega : 3 < max c₂ 4)
      (fun i ↦ by fin_cases i <;>
        first | exact hA.trans_le hcd | exact thetaAux_lt hc₁ hc₂ hπA hA le_rfl _)
      (fun i ↦ by fin_cases i <;>
        first | exact hB.trans_le hcd | exact thetaAux_lt hc₁ hc₂ hπB hB le_rfl _)
      (by rw [← natExp_def (max c₁ 2) c₂ N₀ (m + 1)]
          simpa [r, s, e, Fin.sum_univ_three, add_assoc] using heq)
    have h01 : σ 0 ≠ σ 1 := fun h ↦ by have := σ.injective h; omega
    have hAB : Fintype.card A = Fintype.card B := by
      rcases (by omega : σ 0 = 0 ∨ σ 0 = 1 ∨ σ 1 = 0 ∨ σ 1 = 1) with h0 | h0 | h1 | h1 <;>
        [simpa [r, s, h0] using hσ 0; simpa [r, s, h0] using hσ 0;
         simpa [r, s, h1] using hσ 1; simpa [r, s, h1] using hσ 1]
    have heq' : 2 * Fintype.card B ^ e + (πA.evalFin (natTheta L c₁ c₂ (m + 1) n) a) ^ e =
        2 * Fintype.card B ^ e + (πB.evalFin (natTheta L c₁ c₂ (m + 1) n) b) ^ e := by
      simpa [two_mul, add_assoc, hAB, e, N₀, N] using heq
    exact bgWin_thetaAux hc₁ hc₂ hπA hπB hA hB le_rfl (Or.inr hAB)
      ((Nat.pow_left_inj (Nat.ne_of_gt (one_le_natExp _ _ _ _))).mp (Nat.add_left_cancel heq'))

/-! ### Sharp conditions for the unmodified formula `natChiRaw` -/

private lemma localIso_comp {L : Language.{u, v}} {A B S : Type*} {πA : Interp L A S}
    {πB : Interp L B S} {k k' : ℕ} (σ : Fin k' → Fin k) {a : Fin k → A} {b : Fin k → B}
    (h : Interp.LocalIso πA a πB b) : Interp.LocalIso πA (a ∘ σ) πB (b ∘ σ) :=
  let ⟨h1, h2⟩ := Interp.localIso_iff.mp h; Interp.localIso_iff.mpr
    ⟨fun i j ↦ h1 (σ i) (σ j), fun l ↦ by simpa [InstLiteral.map_comp] using h2 (l.map σ)⟩
private lemma snoc_comp {C : Type*} {k k' : ℕ} (σ : Fin k' → Fin k) (c : Fin k → C) (z : C) :
    Fin.snoc (c ∘ σ) z = Fin.snoc c z ∘ Fin.snoc (Fin.castSucc ∘ σ) (Fin.last k) :=
  funext fun i ↦ by cases i using Fin.lastCases <;> simp
private lemma snoc_self {C : Type*} {n : ℕ} (c : Fin n → C) (i : Fin n) :
    Fin.snoc c (c i) = c ∘ Fin.snoc id i :=
  funext fun j ↦ by cases j using Fin.lastCases <;> simp
private lemma bgWin_comp {L : Language.{u, v}} {A B S : Type*} {πA : Interp L A S}
    {πB : Interp L B S} : ∀ {m k k' : ℕ} (σ : Fin k' → Fin k) {a : Fin k → A} {b : Fin k → B},
    BGWin m πA a πB b → BGWin m πA (a ∘ σ) πB (b ∘ σ)
  | 0, _, _, σ, _, _, h => (bgWin_zero _ _ _ _).mpr (localIso_comp σ ((bgWin_zero _ _ _ _).mp h))
  | _ + 1, _, _, σ, a, b, h => let ⟨hl, e, he⟩ := (bgWin_succ _ _ _ _ _).mp h
    (bgWin_succ _ _ _ _ _).mpr ⟨localIso_comp σ hl, e, fun x ↦ by
      rw [snoc_comp σ a, snoc_comp σ b]; exact bgWin_comp _ (he x)⟩
private lemma card_image_eq {A B : Type*} [DecidableEq A] [DecidableEq B] {n : ℕ} (a : Fin n → A)
    (b : Fin n → B) (heq : ∀ i j : Fin n, a i = a j ↔ b i = b j) :
    (img a).card = (img b).card := by classical
  exact card_bij (fun _ h ↦ b (mem_image.mp h).choose) (fun _ _ ↦ mem_image_of_mem b (mem_univ _))
    (fun _ h₁ _ h₂ h ↦ (mem_image.mp h₁).choose_spec.2.symm.trans
      (((heq _ _).mpr h).trans (mem_image.mp h₂).choose_spec.2))
    fun _ h ↦ let ⟨i, _, hi⟩ := mem_image.mp h; ⟨a i, mem_image_of_mem a (mem_univ i),
      hi ▸ (heq _ i).mp (mem_image.mp (mem_image_of_mem a (mem_univ i))).choose_spec.2⟩
private lemma extend_bij {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {n : ℕ} (a : Fin n → A) (b : Fin n → B) (heq : ∀ i j : Fin n, a i = a j ↔ b i = b j)
    (hAB : Fintype.card A = Fintype.card B) (e_out : {x // x ∈ rem a} ≃ {y // y ∈ rem b}) :
    ∃ h : A ≃ B, (∀ i : Fin n, h (a i) = b i) ∧
      ∀ x (hx : x ∉ img a), h x = (e_out ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩).1 := by classical
  let f x := if hx : x ∈ img a then b (mem_image.mp hx).choose
    else (e_out ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩).1
  have hnb {x} (hx : x ∉ img a) : (e_out ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩).1 ∉ img b :=
    (mem_sdiff.mp (e_out _).2).2
  have hinj : Function.Injective f := fun x₁ x₂ hf ↦ by
    dsimp only [f] at hf; split_ifs at hf with h1 h2
    · exact (mem_image.mp h1).choose_spec.2.symm.trans
        (((heq _ _).mpr hf).trans (mem_image.mp h2).choose_spec.2)
    · exact absurd (hf ▸ mem_image_of_mem b (mem_univ _)) (hnb h2)
    · exact absurd (hf.symm ▸ mem_image_of_mem b (mem_univ _)) (hnb h1)
    · exact congrArg Subtype.val (e_out.injective (Subtype.ext hf))
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hAB⟩),
    fun i ↦ ?_, fun x hx ↦ by change f x = _; dsimp [f]; split_ifs; rfl⟩
  have hi : a i ∈ img a := mem_image_of_mem a (mem_univ i)
  change f (a i) = b i; dsimp [f]; split_ifs; exact (heq _ i).mp (mem_image.mp hi).choose_spec.2
private lemma bgWin_empty_lit {L : Language.{u, v}} {A B : Type*} (hEA : IsEmpty (InstLiteral L A))
    {πA : Interp L A ℕ} {πB : Interp L B ℕ} (h : A ≃ B) :
    ∀ {m n : ℕ} {a : Fin n → A} {b : Fin n → B}, (∀ i, h (a i) = b i) → BGWin m πA a πB b
  | 0, _, a, _, ha => (bgWin_zero _ _ _ _).mpr <| Interp.localIso_iff.mpr
      ⟨fun i j ↦ by simp [← ha i, ← ha j], fun l ↦ (hEA.false (l.map a)).elim⟩
  | _ + 1, _, a, _, ha => (bgWin_succ _ _ _ _ _).mpr ⟨Interp.localIso_iff.mpr
      ⟨fun i j ↦ by simp [← ha i, ← ha j], fun l ↦ (hEA.false (l.map a)).elim⟩,
    h, fun _ ↦ bgWin_empty_lit hEA h fun i ↦ by cases i using Fin.lastCases <;> simp [ha]⟩

section RawSingle
variable {L : Language.{u, v}} [Finite (Σ k, L.Relations k)] {A : Type*} [Fintype A]
private lemma rawAux_zero_empty (hEA : IsEmpty (InstLiteral L A)) (π : Interp L A ℕ) (c₁ c₂ N : ℕ) :
    ∀ (r k : ℕ) (c : Fin k → A), π.evalFin (natThetaRawAux L c₁ c₂ N r k) c = 0
  | 0, k, c => by
    have : natLitCount L k = 0 := let _ := Fintype.ofFinite (InstLiteral L (Fin k))
      Fintype.card_eq_zero_iff.mpr ⟨fun l ↦ hEA.false (l.map c)⟩
    simp [natThetaRawAux, evalFin_nnfSum, this]
  | r + 1, k, c => by
    simp only [natThetaRawAux, Interp.evalFin_ex, evalFin_nnfMul, prod_const, card_univ,
      Fintype.card_fin, Interp.evalFin_conj, rawAux_zero_empty hEA π c₁ c₂ N r (k + 1), mul_zero]
    exact sum_eq_zero fun _ _ ↦ Nat.zero_pow (one_le_natExp _ _ _ _)
private lemma rawAux_lt {π : Interp L A ℕ} {c₁ c₂ N : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hπ : ∀ l, π l < c₁) (hA : Fintype.card A < c₂) : ∀ {m n : ℕ}, n + m ≤ N → ∀ a : Fin n → A,
      π.evalFin (natThetaRawAux L c₁ c₂ N m n) a < natBound c₁ c₂ (natLitCount L N) m
  | 0, n, _, a => lt_of_lt_of_le (by
      simp only [natThetaRawAux, evalFin_nnfSum, sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul, Interp.evalFin_lit]
      simpa [mul_comm] using sum_mul_pow_lt (fun i ↦ π ((natLitEnum L n i).map a)) fun i ↦ hπ _)
    (Nat.pow_le_pow_right hc₁ ((natLitCount_mono L (by omega : n ≤ N)).trans (Nat.le_succ _)))
  | m + 1, n, _, a => by classical
    set N₀ := natLitCount L N; rw [eval_rawAux_succ, natBound_succ]
    refine lt_of_le_of_lt ((sum_le_sum fun x _ ↦ Nat.pow_le_pow_left (if h : x ∈ img a then by
      simp [rawStep, h] else by simpa [rawStep, h] using (rawAux_lt hc₁ hc₂ hπ hA (by omega) _).le)
      _).trans (by simp [sum_const, N₀]))
      (Nat.mul_lt_mul_of_pos_right hA (pow_pos (one_le_natBound hc₁ hc₂ N₀ m) _))
private lemma rawAux_pos [DecidableEq A] {π : Interp L A ℕ} (hmd : π.IsModelDefining) {c₁ c₂ N : ℕ}
    (hc₁ : 1 ≤ c₁) (hpos : 1 ≤ natLitCount L N) : ∀ {m n : ℕ}, n + m = N → ∀ {a : Fin n → A},
    m ≤ (rem a).card → 1 ≤ π.evalFin (natThetaRawAux L c₁ c₂ N m n) a
  | 0, n, hN, a, _ => by
    obtain rfl : n = N := by omega
    let l₀ := natLitEnum L n ⟨0, hpos⟩; let l := if π (l₀.map a) = 0 then l₀.neg else l₀
    have hl : 1 ≤ π (l.map a) := by
      dsimp [l]; split_ifs with hz
      · exact Nat.pos_of_ne_zero (by simpa [InstLiteral.map_neg] using
          ((Interp.isModelDefining_iff.mp hmd) (l₀.map a)).mp hz)
      · exact Nat.pos_of_ne_zero hz
    simp only [natThetaRawAux, evalFin_nnfSum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      Interp.evalFin_lit]
    have hs := single_le_sum (f := fun i : Fin (natLitCount L n) ↦
      c₁ ^ i.val * π (InstLiteral.map a (natLitEnum L n i))) (fun _ _ ↦ Nat.zero_le _)
      (mem_univ ((natLitEnum L n).symm l))
    rw [Equiv.apply_symm_apply] at hs
    exact (Nat.succ_le_of_lt (Nat.mul_pos (one_le_pow₀ hc₁) hl)).trans hs
  | m + 1, n, _, a, hm => by
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (rem a).card)
    have hr := rawAux_pos hmd hc₁ hpos (by omega : (n + 1) + m = N)
      (by rw [sdiff_snoc, card_erase_of_mem hx]; omega) (c₂ := c₂)
    rw [eval_rawAux_succ]
    have hs := single_le_sum (f := fun y ↦ rawStep π c₁ c₂ N m n a y ^ natExp c₁ c₂
      (natLitCount L N) m) (fun _ _ ↦ Nat.zero_le _) (mem_univ x)
    dsimp only [rawStep] at hs
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (mem_sdiff.mp hx).2, one_mul] at hs
    exact (one_le_pow₀ hr).trans hs
private lemma rawStep_zero_iff [DecidableEq A] {π : Interp L A ℕ} (hm : π.IsModelDefining)
    {c₁ c₂ m n : ℕ} (hc₁ : 1 ≤ c₁) (hpos : 1 ≤ natLitCount L (n + (m + 1))) {c : Fin n → A}
    (hmc : m + 1 ≤ (rem c).card) (z : A) :
    (rawStep π c₁ c₂ (n + (m + 1)) m n c z = 0) ↔ z ∈ img c := by
  by_cases hz : z ∈ img c; · simp [rawStep, hz]
  have hmem : z ∈ rem c := mem_sdiff.mpr ⟨mem_univ _, hz⟩
  have h1 := rawAux_pos hm hc₁ hpos (m := m) (n := n + 1) (c₂ := c₂) (a := Fin.snoc c z) (by omega)
    (by rw [sdiff_snoc, card_erase_of_mem hmem]; omega)
  dsimp only [rawStep]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz, one_mul]
  exact ⟨fun h ↦ absurd h (Nat.ne_of_gt h1), fun h ↦ absurd h hz⟩
private lemma rawStep_lt [DecidableEq A] {π : Interp L A ℕ} {c₁ c₂ m n : ℕ} (hc₁ : 1 ≤ c₁)
    (hc₂ : 1 ≤ c₂) (hπ : ∀ l, π l < c₁) (hA : Fintype.card A < c₂) (c : Fin n → A) (z : A) :
    rawStep π c₁ c₂ (n + (m + 1)) m n c z < natBound c₁ c₂ (natLitCount L (n + (m + 1))) m := by
  dsimp only [rawStep]; split_ifs
  · rw [zero_mul]; exact one_le_natBound hc₁ hc₂ _ m
  · rw [one_mul]; exact rawAux_lt hc₁ hc₂ hπ hA (by omega) _
end RawSingle

private lemma triple_sum_cancel {A B : Type*} [Fintype A] [Fintype B] {c₂ d : ℕ}
    (hA : Fintype.card A < c₂) (hB : Fintype.card B < c₂) {r : A → ℕ} {s : B → ℕ}
    (hr : ∀ x, r x < d) (hs : ∀ y, s y < d) (hz : cnt r 0 = cnt s 0)
    (heq : 2 * Fintype.card A + ∑ x : A, r x ^ complNExp (max c₂ 4) d =
      2 * Fintype.card B + ∑ y : B, s y ^ complNExp (max c₂ 4) d) :
    Fintype.card A = Fintype.card B ∧ ∃ e : A ≃ B, ∀ x, r x = s (e x) := by
  set e := complNExp (max c₂ 4) d; rcases le_or_gt d 1 with hd1 | hd2
  · exact ⟨(card_filter_eq_iff.mpr fun x _ ↦ by have := hr x; omega).symm.trans
        (hz.trans (card_filter_eq_iff.mpr fun y _ ↦ by have := hs y; omega)),
      equiv_of_cnt_eq hr hs fun v hv ↦ by obtain rfl : v = 0 := (by omega); exact hz⟩
  · have hge2 := sum_pow_cnt_eq_ge hr hs (2 * Fintype.card A) (2 * Fintype.card B) heq
      (fun _ hv1 hvd ↦ lt_of_le_of_lt (by gcongr) (two_mul_add_lt hv1 hvd.le))
      (fun _ hv1 hvd ↦ lt_of_le_of_lt (by gcongr) (two_mul_add_lt hv1 hvd.le))
    have hsp (h : ℕ → ℕ) : ∑ v ∈ range d, h v = ∑ j ∈ range (d - 2), h (j + 2) + h 1 + h 0 := by
      rw [show d = d - 2 + 1 + 1 by omega, sum_range_succ', sum_range_succ']; rfl
    have hAe := (sum_cnt_eq r hr).symm; have hBe := (sum_cnt_eq s hs).symm
    have hpA := sum_pow_cnt (e := e) r hr; have hpB := sum_pow_cnt (e := e) s hs
    have hzpow : (0 : ℕ) ^ e = 0 := Nat.zero_pow (one_le_complNExp _ _)
    rw [hsp] at hAe hBe hpA hpB; simp only [hzpow, mul_zero, add_zero, one_pow, mul_one] at hpA hpB
    have hc2 j (hj : j ∈ range (d - 2)) :=
      hge2 (j + 2) (by omega) (by have := mem_range.mp hj; omega)
    have htc := sum_congr (s₁ := range (d - 2)) rfl hc2
    have htp := sum_congr (s₁ := range (d - 2)) rfl fun j hj ↦ congrArg (· * (j + 2) ^ e) (hc2 j hj)
    rw [hAe, hBe, hpA, hpB, hz, htc, htp] at heq; have hc1 : cnt r 1 = cnt s 1 := by omega
    refine ⟨by rw [hAe, hBe, hz, htc, hc1], equiv_of_cnt_eq hr hs fun v hv ↦ ?_⟩
    rcases (by omega : v = 0 ∨ v = 1 ∨ 2 ≤ v) with rfl | rfl | hv2; exacts [hz, hc1, hge2 v hv2 hv]

private lemma bgWin_natChiRaw {L : Language.{u, v}} [Finite (Σ k, L.Relations k)] {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] [DecidableEq A] {πA : Interp L A ℕ}
    {πB : Interp L B ℕ} (hmA : πA.IsModelDefining) (hmB : πB.IsModelDefining) {c₁ c₂ : ℕ}
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hπA : ∀ l, πA l < c₁) (hπB : ∀ l, πB l < c₁)
    (hA : Fintype.card A < c₂) (hB : Fintype.card B < c₂) : ∀ {m n : ℕ} {a : Fin n → A}
    {b : Fin n → B}, (∀ i j : Fin n, a i = a j ↔ b i = b j) → m ≤ (rem a).card →
    πA.evalFin (natChiRaw L c₁ c₂ m n) a = πB.evalFin (natChiRaw L c₁ c₂ m n) b →
    BGWin m πA a πB b
  | 0, n, a, b, heq, _, hval => by
    rw [bgWin_zero, Interp.localIso_iff]; refine ⟨heq, fun l ↦ ?_⟩
    simp only [natChiRaw, natThetaRaw, natThetaRawAux, evalFin_nnfSum, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, Interp.evalFin_lit] at hval
    simpa using congrFun (sum_mul_pow_inj (b := c₁) (fun i ↦ hπA ((natLitEnum L n i).map a))
      (fun i ↦ hπB ((natLitEnum L n i).map b)) (by simpa [mul_comm] using hval))
      ((natLitEnum L n).symm l)
  | m + 1, n, a, b, heq, hmcard, hval => by
    let _ := Classical.decEq B; set N := n + (m + 1)
    rw [eval_chiRaw_succ, eval_chiRaw_succ] at hval
    have hval' :=
      (Nat.pow_left_inj (Nat.ne_of_gt (one_le_natExp c₁ c₂ (natLitCount L N) (m + 1)))).mp hval
    dsimp only [natThetaRaw] at hval'
    have hsA : (rem a).card + (img a).card = Fintype.card A :=
      (card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ
    have hsB : (rem b).card + (img b).card = Fintype.card B :=
      (card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ
    have him := card_image_eq a b heq
    by_cases hzero : natLitCount L N = 0
    · have hEA : IsEmpty (InstLiteral L A) := ⟨fun l ↦ Nat.ne_of_gt (by
        let _ := Fintype.ofFinite (InstLiteral L (Fin N))
        exact Fintype.card_pos_iff.mpr ⟨⟨_, l.rel, l.pos, fun _ ↦ ⟨0, by omega⟩⟩⟩) hzero⟩
      have hEB : IsEmpty (InstLiteral L B) :=
        ⟨fun l ↦ hEA.false ⟨_, l.rel, l.pos, fun _ ↦ Classical.arbitrary A⟩⟩
      have hAB : Fintype.card A = Fintype.card B := by
        rw [rawAux_zero_empty hEA, rawAux_zero_empty hEB] at hval'; omega
      obtain ⟨h, ha, _⟩ := extend_bij a b heq hAB
        (Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; omega))
      exact bgWin_empty_lit hEA h ha
    · have hpos := Nat.pos_of_ne_zero hzero
      have hmcardB : m + 1 ≤ (rem b).card := by_contra fun hlt ↦ by
        have hB0 := rawAux_zero_of_card_lt (π := πB) c₁ c₂ N (not_le.mp hlt)
        have hA1 := rawAux_pos hmA hc₁ hpos (c₂ := c₂) rfl hmcard (π := πA) (a := a)
        rw [hB0, add_zero] at hval'; omega
      let r := rawStep πA c₁ c₂ N m n a; let s := rawStep πB c₁ c₂ N m n b
      have hr0 := rawStep_zero_iff hmA hc₁ hpos hmcard (c₂ := c₂)
      have hs0 := rawStep_zero_iff hmB hc₁ hpos hmcardB (c₂ := c₂)
      have hz_eq : cnt r 0 = cnt s 0 := by
        dsimp only [cnt]; rw [filter_congr fun x _ ↦ hr0 x, filter_congr fun y _ ↦ hs0 y]
        simpa [filter_mem_eq_inter] using him
      rw [eval_rawAux_succ, eval_rawAux_succ] at hval'
      obtain ⟨hAB, e, he⟩ := triple_sum_cancel hA hB (rawStep_lt hc₁ hc₂ hπA hA a)
        (rawStep_lt hc₁ hc₂ hπB hB b) hz_eq (by simpa [natExp_def] using hval')
      have he_mem (x : A) : x ∈ img a ↔ e x ∈ img b := by rw [← hr0 x, ← hs0 (e x), he x]
      obtain ⟨h, ha_fix, hx_out⟩ := extend_bij a b heq hAB
        (Equiv.subtypeEquiv e fun x ↦ by simp [mem_sdiff, he_mem x])
      have hstep x (hx : x ∉ img a) : BGWin m πA (Fin.snoc a x) πB (Fin.snoc b (h x)) := by
        have hnb : h x ∉ img b := hx_out x hx ▸ fun hb ↦ hx ((he_mem x).mpr hb)
        have hθ : πA.evalFin (natThetaRaw L c₁ c₂ m (n + 1)) (Fin.snoc a x) =
            πB.evalFin (natThetaRaw L c₁ c₂ m (n + 1)) (Fin.snoc b (h x)) := by
          dsimp only [natThetaRaw]; rw [show n + 1 + m = n + (m + 1) by omega]
          have hxe : h x = e x := hx_out x hx; have hex := he x; dsimp only [r, s, rawStep] at hex
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx,
            ite_eq_right_iff.mpr fun h ↦ absurd h (hxe ▸ hnb), one_mul, one_mul] at hex; rwa [hxe]
        have hm' : m ≤ (rem (Fin.snoc a x)).card := by
          have hm : x ∈ rem a := mem_sdiff.mpr ⟨mem_univ _, hx⟩
          rw [sdiff_snoc, card_erase_of_mem hm]; have := card_pos.mpr ⟨x, hm⟩; omega
        have hsn k : h (Fin.snoc (α := fun _ ↦ A) a x k) = Fin.snoc (α := fun _ ↦ B) b (h x) k :=
          Fin.lastCases (by simp) (fun j ↦ by simp [ha_fix j]) k
        refine bgWin_natChiRaw hmA hmB hc₁ hc₂ hπA hπB hA hB
          (fun i j ↦ h.apply_eq_iff_eq.symm.trans (by rw [hsn, hsn])) hm' ?_
        cases m with | zero => exact hθ | succ _ => rw [eval_chiRaw_succ, eval_chiRaw_succ, hAB, hθ]
      obtain ⟨x₀, hx₀⟩ := card_pos.mp (by omega : 0 < (rem a).card)
      have hprev : BGWin m πA a πB b := by
        simpa [Function.comp_def] using bgWin_comp Fin.castSucc (hstep x₀ (mem_sdiff.mp hx₀).2)
      rw [bgWin_succ]; refine ⟨hprev.localIso, h, fun x ↦ ?_⟩
      by_cases hx : x ∈ img a
      · obtain ⟨i₀, _, rfl⟩ := mem_image.mp hx
        rw [ha_fix i₀, snoc_self a i₀, snoc_self b i₀]; exact bgWin_comp _ hprev
      · exact hstep x hx

/-- **Sharp `thm-complN` for `natChiRaw`**: holds under `∀ i j, a i = a j ↔ b i = b j` and
`m ≤ |A \ range a|` with `IsModelDefining`, `1 ≤ c₁`, `1 ≤ c₂`. -/
theorem thm_complN_raw_sharp {L : Language.{u, v}} [Finite (Σ k, L.Relations k)]
    {A : Type w} {B : Type w'} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {πA : Interp L A ℕ} {πB : Interp L B ℕ} (hmA : πA.IsModelDefining) (hmB : πB.IsModelDefining)
    {c₁ c₂ m n : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hπA : ∀ l, πA l < c₁) (hπB : ∀ l, πB l < c₁)
    (hA : Fintype.card A < c₂) (hB : Fintype.card B < c₂) (a : Fin n → A) (b : Fin n → B)
    (heq_ab : ∀ i j : Fin n, a i = a j ↔ b i = b j)
    (hmcard : by classical exact m ≤ (Finset.univ \ Finset.univ.image a).card) :
    (BGWin m πA a πB b ↔
        πA.evalFin (natChiRaw L c₁ c₂ m n) a = πB.evalFin (natChiRaw L c₁ c₂ m n) b) ∧
      (πA.evalFin (natChiRaw L c₁ c₂ m n) a = πB.evalFin (natChiRaw L c₁ c₂ m n) b ↔
        Interp.RankEquivFin m πA a πB b) :=
  tfae_of_evalFin_imp _ (qr_natChiRaw_le L c₁ c₂ m n) fun h ↦ by classical
    exact bgWin_natChiRaw hmA hmB hc₁ hc₂ hπA hπB hA hB heq_ab (by convert hmcard) h

/-- **Sharp `thm-complN` for sentences (`n = 0`)**: `natChiRaw` characterizes `BG_m` and `≡_m`
whenever `m ≤ |A|`. -/
theorem thm_complN_raw_sentence {L : Language.{u, v}} [Finite (Σ k, L.Relations k)]
    {A : Type w} {B : Type w'} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {πA : Interp L A ℕ} {πB : Interp L B ℕ} (hmA : πA.IsModelDefining) (hmB : πB.IsModelDefining)
    {c₁ c₂ m : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hπA : ∀ l, πA l < c₁) (hπB : ∀ l, πB l < c₁)
    (hA : Fintype.card A < c₂) (hB : Fintype.card B < c₂) (hmcard : m ≤ Fintype.card A) :
    (BGWin m πA Fin.elim0 πB Fin.elim0 ↔ πA.evalFin (natChiRaw L c₁ c₂ m 0) Fin.elim0 =
        πB.evalFin (natChiRaw L c₁ c₂ m 0) Fin.elim0) ∧
      (πA.evalFin (natChiRaw L c₁ c₂ m 0) Fin.elim0 =
        πB.evalFin (natChiRaw L c₁ c₂ m 0) Fin.elim0 ↔
          Interp.RankEquivFin m πA Fin.elim0 πB Fin.elim0) := by classical
  exact thm_complN_raw_sharp hmA hmB hc₁ hc₂ hπA hπB hA hB Fin.elim0 Fin.elim0
    (fun i ↦ i.elim0) (by simpa [image_empty] using hmcard)

/-! ### Polynomial-box bijection (`lem-complNX`) and `ℕ[X]` completeness -/

/-- Bounded-coefficient, bounded-exponent polynomial box `ℕ[X](c, e)`. -/
def InNatPolyBox {X : Type u} (c e : ℕ) (p : NatPolySemiring X) : Prop :=
  (∀ m : X →₀ ℕ, p.poly.coeff m < c) ∧ ∀ m ∈ p.poly.support, ∀ x : X, m x < e
@[simp] theorem inNatPolyBox_iff {X : Type u} {c e : ℕ} {p : NatPolySemiring X} :
    InNatPolyBox c e p ↔
      (∀ m : X →₀ ℕ, p.poly.coeff m < c) ∧ ∀ m ∈ p.poly.support, ∀ x : X, m x < e := Iff.rfl
/-- Variable assignment `α x = c ^ (e ^ (equivFin X x).val)` witnessing `lem-complNX`. -/
noncomputable def complNXAssign (X : Type u) [Fintype X] (c e : ℕ) (x : X) : ℕ :=
  c ^ (e ^ (Fintype.equivFin X x).val)
@[simp] theorem complNXAssign_apply (X : Type u) [Fintype X] (c e : ℕ) (x : X) :
    complNXAssign X c e x = c ^ (e ^ (Fintype.equivFin X x).val) := by rfl

private noncomputable def monIdxEquiv (X : Type u) [Fintype X] (e : ℕ) :
    (X → Fin e) ≃ Fin (e ^ Fintype.card X) := let σ := Fintype.equivFin X
  Equiv.trans ⟨fun f i ↦ f (σ.symm i), fun g x ↦ g (σ x),
    fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩ finFunctionFinEquiv
private noncomputable def monOfFin (X : Type u) [Fintype X] (e : ℕ)
    (j : Fin (e ^ Fintype.card X)) : X →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun x ↦ ((monIdxEquiv X e).symm j x).val
private lemma coeff_sum_monOfFin {X : Type u} [Fintype X] {e : ℕ}
    (g : Fin (e ^ Fintype.card X) → ℕ) (m : X →₀ ℕ) :
    (∑ j : Fin (e ^ Fintype.card X), MvPolynomial.monomial (monOfFin X e j) (g j)).coeff m =
      if hm : ∀ x, m x < e then g (monIdxEquiv X e fun x ↦ ⟨m x, hm x⟩) else 0 := by classical
  rw [MvPolynomial.coeff_sum]; simp only [MvPolynomial.coeff_monomial]; split_ifs with hm
  · have hiff j : monOfFin X e j = m ↔ j = monIdxEquiv X e fun x ↦ ⟨m x, hm x⟩ :=
      ⟨fun h ↦ (monIdxEquiv X e).symm_apply_eq.mp (funext fun x ↦ Fin.ext <| by
        simpa [monOfFin] using DFunLike.congr_fun h x),
       fun h ↦ Finsupp.ext fun x ↦ by simp [monOfFin, h]⟩
    simp [hiff]
  · exact sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (fun x ↦ h ▸ by simp [monOfFin]) hm
private noncomputable def boxFunEquiv (X : Type u) [Fintype X] {c e : ℕ} (hc : 1 ≤ c) :
    {p : NatPolySemiring X // InNatPolyBox c e p} ≃ (Fin (e ^ Fintype.card X) → Fin c) where
  toFun p j := ⟨p.1.poly.coeff (monOfFin X e j), p.2.1 _⟩
  invFun g := ⟨⟨∑ j, MvPolynomial.monomial (monOfFin X e j) (g j).val⟩,
    ⟨fun _ ↦ by rw [coeff_sum_monOfFin]; split_ifs; exacts [(g _).isLt, by omega], fun m hm x ↦ by
      have hs := MvPolynomial.mem_support_iff.mp hm; rw [coeff_sum_monOfFin] at hs
      by_contra hlt; rw [dite_eq_right_iff.mpr fun h ↦ absurd (h x) hlt] at hs; simp at hs⟩⟩
  left_inv p := Subtype.ext <| NatPolySemiring.ext <| MvPolynomial.ext _ _ fun m ↦ by
    dsimp; rw [coeff_sum_monOfFin]; split_ifs with hm
    · exact congrArg p.1.poly.coeff (Finsupp.ext fun x ↦ by simp [monOfFin])
    · by_contra hne; exact hm fun x ↦ p.2.2 m (MvPolynomial.mem_support_iff.mpr (Ne.symm hne)) x
  right_inv g := funext fun j₀ ↦ Fin.ext <| by
    dsimp; rw [coeff_sum_monOfFin]; split_ifs with hm
    · exact congrArg (fun j ↦ (g j).val) ((congrArg (monIdxEquiv X e)
        (funext fun _ ↦ Fin.ext rfl)).trans ((monIdxEquiv X e).apply_symm_apply j₀))
    · exact absurd (fun x ↦ by simp [monOfFin]) hm

/-- Bijection from the bounded polynomial box `ℕ[X](c, e)` onto `Fin (c ^ (e ^ |X|))`. -/
noncomputable def complNXEquiv {X : Type u} [Fintype X] {c e : ℕ} (hc : 1 ≤ c) :
    {p : NatPolySemiring X // InNatPolyBox c e p} ≃ Fin (c ^ (e ^ Fintype.card X)) :=
  Equiv.trans (boxFunEquiv X hc) finFunctionFinEquiv
theorem complNXEquiv_apply_val {X : Type u} [Fintype X] {c e : ℕ} (hc : 1 ≤ c)
    (p : {p : NatPolySemiring X // InNatPolyBox c e p}) :
    (complNXEquiv hc p).val = NatPolySemiring.evalHom (complNXAssign X c e) p.1 := by
  have heval (j : Fin (e ^ Fintype.card X)) (a : ℕ) : MvPolynomial.eval (complNXAssign X c e)
      (MvPolynomial.monomial (monOfFin X e j) a) = a * c ^ j.val := by
    rw [MvPolynomial.eval_monomial, Finsupp.prod_of_support_subset _ (subset_univ _) _
      (fun _ _ ↦ pow_zero _), prod_congr rfl fun _ _ ↦ by
      rw [complNXAssign_apply, ← pow_mul, mul_comm], prod_pow_eq_pow_sum]
    conv_rhs => rw [← (monIdxEquiv X e).apply_symm_apply j]
    congr 2; dsimp [monOfFin, monIdxEquiv]; rw [finFunctionFinEquiv_apply]
    exact (Fintype.sum_equiv (Fintype.equivFin X).symm _ _ fun _ ↦ by simp).symm
  have hpoly : p.1.poly = ∑ j, MvPolynomial.monomial (monOfFin X e j) (boxFunEquiv X hc p j).val :=
    congrArg (fun x : {q // _} ↦ x.1.poly) ((boxFunEquiv X hc).symm_apply_apply p).symm
  rw [NatPolySemiring.evalHom_def, hpoly, map_sum, sum_congr rfl fun j _ ↦ heval j _]
  dsimp [complNXEquiv, boxFunEquiv]; rw [finFunctionFinEquiv_apply]
theorem evalHom_complNXAssign_lt {X : Type u} [Fintype X] {c e : ℕ} (hc : 1 ≤ c)
    {p : NatPolySemiring X} (hp : InNatPolyBox c e p) :
    NatPolySemiring.evalHom (complNXAssign X c e) p < c ^ (e ^ Fintype.card X) :=
  complNXEquiv_apply_val hc ⟨p, hp⟩ ▸ (complNXEquiv hc ⟨p, hp⟩).isLt
private lemma assign_injOn {X : Type u} [Fintype X] {c e : ℕ} (hc : 1 ≤ c) :
    Set.InjOn (NatPolySemiring.evalHom (complNXAssign X c e)) {p | InNatPolyBox c e p} :=
  fun _ hp₁ _ hp₂ hp ↦ congrArg Subtype.val ((complNXEquiv hc).injective (a₁ := ⟨_, hp₁⟩)
    (a₂ := ⟨_, hp₂⟩) (Fin.ext <| by rwa [complNXEquiv_apply_val hc, complNXEquiv_apply_val hc]))
/-- **Lemma `lem-complNX`**: `evalHom (complNXAssign X c e)` restricts to a bijection from
`ℕ[X](c, e)` onto `{k : ℕ | k < c ^ (e ^ |X|)}`. -/
theorem lem_complNX {X : Type u} [Fintype X] {c e : ℕ} (hc : 1 ≤ c) :
    ∃ α : X → ℕ, Set.BijOn (NatPolySemiring.evalHom α) {p | InNatPolyBox c e p}
      {k : ℕ | k < c ^ (e ^ Fintype.card X)} :=
  ⟨complNXAssign X c e, fun _ hp ↦ evalHom_complNXAssign_lt hc hp, assign_injOn hc, fun k hk ↦
    ⟨((complNXEquiv hc).symm ⟨k, hk⟩).1, ((complNXEquiv hc).symm ⟨k, hk⟩).2,
      by rw [← complNXEquiv_apply_val hc]; simp⟩⟩

/-! ### Completeness on `ℕ[X]` (`thm-complNX`) and `thm-soundcomplNNX` -/

private lemma bgWin_of_localIso {L : Language.{u, v}} {A B S T : Type*} {πA : Interp L A S}
    {πB : Interp L B S} {πA' : Interp L A T} {πB' : Interp L B T} (hloc : ∀ {k} {a : Fin k → A}
    {b : Fin k → B}, Interp.LocalIso πA a πB b → Interp.LocalIso πA' a πB' b) :
    ∀ {m n : ℕ} {a : Fin n → A} {b : Fin n → B}, BGWin m πA a πB b → BGWin m πA' a πB' b
  | 0, _, _, _, hw => (bgWin_zero _ _ _ _).mpr (hloc ((bgWin_zero _ _ _ _).mp hw))
  | _ + 1, _, _, _, hw => let ⟨h1, e, he⟩ := (bgWin_succ _ _ _ _ _).mp hw
    (bgWin_succ _ _ _ _ _).mpr ⟨hloc h1, e, fun x ↦ bgWin_of_localIso hloc (he x)⟩
private lemma bgWin_of_complNXAssign {X : Type u} [Fintype X] {L : Language.{v, w'}} {A B : Type*}
    {πA : Interp L A (NatPolySemiring X)} {πB : Interp L B (NatPolySemiring X)} {c e m n : ℕ}
    (hc : 1 ≤ c) (hπA : ∀ l, InNatPolyBox c e (πA l)) (hπB : ∀ l, InNatPolyBox c e (πB l))
    {a : Fin n → A} {b : Fin n → B} (hw : BGWin m (πA.mapVal (NatPolySemiring.evalHom
      (complNXAssign X c e))) a (πB.mapVal (NatPolySemiring.evalHom (complNXAssign X c e))) b) :
    BGWin m πA a πB b := bgWin_of_localIso (fun hl ↦ let ⟨h1, h2⟩ := Interp.localIso_iff.mp hl
  Interp.localIso_iff.mpr ⟨h1, fun l ↦ assign_injOn hc (hπA _) (hπB _)
    (by simpa [Interp.mapVal_apply] using h2 l)⟩) hw
private lemma md_mapVal_injOn {L : Language.{u, v}} {A S T : Type*} [Zero S] [Zero T]
    {π : Interp L A S} (h : S → T) (h0_map : h 0 = 0) {U : Set S} (hm : π.IsModelDefining)
    (h0 : (0 : S) ∈ U) (hU : ∀ l, π l ∈ U) (hinj : Set.InjOn h U) :
    (π.mapVal h).IsModelDefining := Interp.isModelDefining_iff.mpr fun l ↦ by
  have hiff l' : h (π l') = 0 ↔ π l' = 0 :=
    ⟨fun hz ↦ hinj (hU l') h0 (hz.trans h0_map.symm), fun hz ↦ by rw [hz, h0_map]⟩
  simp only [Interp.mapVal_apply, ne_eq, hiff]; exact (Interp.isModelDefining_iff.mp hm) l

/-- **Unconditional `thm-complNX`**: `BG_m`, `natChi`, and `≡_m` coincide on bounded `ℕ[X]`
interpretations (`[Fintype X]`, `c₁ = c ^ (e ^ |X|)`). -/
theorem thm_complNX {X : Type u} [Fintype X] {L : Language.{v, w'}} [Finite (Σ k, L.Relations k)]
    {A : Type w} {B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    {πA : Interp L A (NatPolySemiring X)} {πB : Interp L B (NatPolySemiring X)} {c e c₂ m n : ℕ}
    (hc : 1 ≤ c) (hc₂ : 1 ≤ c₂) (hπA : ∀ l, InNatPolyBox c e (πA l))
    (hπB : ∀ l, InNatPolyBox c e (πB l)) (hA : Fintype.card A < c₂) (hB : Fintype.card B < c₂)
    (a : Fin n → A) (b : Fin n → B) : let c₁ := c ^ (e ^ Fintype.card X)
    (BGWin m πA a πB b ↔ πA.evalFin (natChi L c₁ c₂ m n) a = πB.evalFin (natChi L c₁ c₂ m n) b) ∧
      (πA.evalFin (natChi L c₁ c₂ m n) a = πB.evalFin (natChi L c₁ c₂ m n) b ↔
        Interp.RankEquivFin m πA a πB b) := by
  intro c₁; refine tfae_of_evalFin_imp _ (qr_natChi_le L c₁ c₂ m n) fun heq ↦
    bgWin_of_complNXAssign hc hπA hπB ((thm_complN (one_le_pow₀ hc) hc₂
      (fun l ↦ by rw [Interp.mapVal_apply]; exact evalHom_complNXAssign_lt hc (hπA l))
      (fun l ↦ by rw [Interp.mapVal_apply]; exact evalHom_complNXAssign_lt hc (hπB l))
      hA hB a b).1.mpr (by rw [← Interp.evalFin_comp, ← Interp.evalFin_comp, heq]))

/-- **Sharp `thm-complNX` for `natChiRaw`**: holds under `a_i = a_j ↔ b_i = b_j` and
`m ≤ |A \ range a|` on model-defining `ℕ[X]`-interpretations. -/
theorem thm_complNX_raw_sharp {X : Type u} [Fintype X] {L : Language.{v, w'}}
    [Finite (Σ k, L.Relations k)] {A : Type w} {B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    [Nonempty B] {πA : Interp L A (NatPolySemiring X)} {πB : Interp L B (NatPolySemiring X)}
    (hmA : πA.IsModelDefining) (hmB : πB.IsModelDefining) {c e c₂ m n : ℕ} (hc : 1 ≤ c)
    (hc₂ : 1 ≤ c₂) (hπA : ∀ l, InNatPolyBox c e (πA l)) (hπB : ∀ l, InNatPolyBox c e (πB l))
    (hA : Fintype.card A < c₂) (hB : Fintype.card B < c₂) (a : Fin n → A) (b : Fin n → B)
    (heq_ab : ∀ i j : Fin n, a i = a j ↔ b i = b j)
    (hmcard : by classical exact m ≤ (Finset.univ \ Finset.univ.image a).card) :
    let c₁ := c ^ (e ^ Fintype.card X)
    (BGWin m πA a πB b ↔ πA.evalFin (natChiRaw L c₁ c₂ m n) a =
        πB.evalFin (natChiRaw L c₁ c₂ m n) b) ∧
      (πA.evalFin (natChiRaw L c₁ c₂ m n) a = πB.evalFin (natChiRaw L c₁ c₂ m n) b ↔
        Interp.RankEquivFin m πA a πB b) := by
  intro c₁; refine tfae_of_evalFin_imp _ (qr_natChiRaw_le L c₁ c₂ m n) fun heq ↦ ?_
  let h := NatPolySemiring.evalHom (complNXAssign X c e)
  have h0 : InNatPolyBox c e (0 : NatPolySemiring X) :=
    ⟨fun _ ↦ by simpa using Nat.succ_le_iff.mp hc, fun _ hm _ ↦ by simp at hm⟩
  exact bgWin_of_complNXAssign hc hπA hπB ((thm_complN_raw_sharp
    (md_mapVal_injOn h (map_zero h) hmA h0 hπA (assign_injOn hc))
    (md_mapVal_injOn h (map_zero h) hmB h0 hπB (assign_injOn hc)) (one_le_pow₀ hc) hc₂
    (fun l ↦ by rw [Interp.mapVal_apply]; exact evalHom_complNXAssign_lt hc (hπA l))
    (fun l ↦ by rw [Interp.mapVal_apply]; exact evalHom_complNXAssign_lt hc (hπB l))
    hA hB a b heq_ab hmcard).1.mpr (by rw [← Interp.evalFin_comp, ← Interp.evalFin_comp, heq]))

/-- **Sharp `thm-complNX` for sentences (`n = 0`)**: `natChiRaw` characterizes `BG_m` and `≡_m` on
bounded `ℕ[X]`-interpretations whenever `m ≤ |A|`. -/
theorem thm_complNX_raw_sentence {X : Type u} [Fintype X] {L : Language.{v, w'}}
    [Finite (Σ k, L.Relations k)] {A : Type w} {B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    [Nonempty B] {πA : Interp L A (NatPolySemiring X)} {πB : Interp L B (NatPolySemiring X)}
    (hmA : πA.IsModelDefining) (hmB : πB.IsModelDefining) {c e c₂ m : ℕ} (hc : 1 ≤ c)
    (hc₂ : 1 ≤ c₂) (hπA : ∀ l, InNatPolyBox c e (πA l)) (hπB : ∀ l, InNatPolyBox c e (πB l))
    (hA : Fintype.card A < c₂) (hB : Fintype.card B < c₂) (hmcard : m ≤ Fintype.card A) :
    let c₁ := c ^ (e ^ Fintype.card X)
    (BGWin m πA Fin.elim0 πB Fin.elim0 ↔ πA.evalFin (natChiRaw L c₁ c₂ m 0) Fin.elim0 =
        πB.evalFin (natChiRaw L c₁ c₂ m 0) Fin.elim0) ∧
      (πA.evalFin (natChiRaw L c₁ c₂ m 0) Fin.elim0 =
        πB.evalFin (natChiRaw L c₁ c₂ m 0) Fin.elim0 ↔
          Interp.RankEquivFin m πA Fin.elim0 πB Fin.elim0) := by classical
  exact thm_complNX_raw_sharp hmA hmB hc hc₂ hπA hπB hA hB Fin.elim0 Fin.elim0
    (fun i ↦ i.elim0) (by simpa [image_empty] using hmcard)

/-- **`thm-complN` gives `BGmCompleteFin ℕ m`** (sentence completeness on `ℕ`). -/
theorem bgmCompleteFin_nat (m : ℕ) : BGmCompleteFin ℕ m := by classical
  intro L _ _ A B _ _ _ _ πA πB _ _ hr
  let _ := Fintype.ofFinite (InstLiteral L A); let _ := Fintype.ofFinite (InstLiteral L B)
  have hT := thm_complN (m := m) (c₁ := 1 + univ.sup πA + univ.sup πB)
    (c₂ := 1 + Fintype.card A + Fintype.card B) (by omega) (by omega)
    (fun l ↦ (le_sup (f := πA) (mem_univ l)).trans_lt (by omega))
    (fun l ↦ (le_sup (f := πB) (mem_univ l)).trans_lt (by omega))
    (by omega) (by omega) Fin.elim0 Fin.elim0
  exact hT.1.mpr (hT.2.mpr hr)

private noncomputable def liftPolyHom {X Y : Type*} (g : X → MvPolynomial Y ℕ) :
    NatPolySemiring X →+* NatPolySemiring Y := let φ := MvPolynomial.eval₂Hom MvPolynomial.C g
  ⟨⟨⟨fun p ↦ ⟨φ p.poly⟩, NatPolySemiring.ext (map_one φ)⟩,
    fun p q ↦ NatPolySemiring.ext (map_mul φ p.poly q.poly)⟩,
    NatPolySemiring.ext (map_zero φ), fun p q ↦ NatPolySemiring.ext (map_add φ p.poly q.poly)⟩

/-- **Completeness of `BG_m` on `ℕ[X]`** (`BGmCompleteFin (NatPolySemiring X) m`) for arbitrary
variable sets `X : Type u` (reducing to finite variable support `Y : Finset X`). -/
theorem bgmCompleteFin_natPolySemiring {X : Type u} (m : ℕ) :
    BGmCompleteFin (NatPolySemiring X) m := by classical
  intro L _ _ A B _ _ _ _ πA πB _ _ hr
  let _ := Fintype.ofFinite (InstLiteral L A); let _ := Fintype.ofFinite (InstLiteral L B)
  let Y : Finset X :=
    (univ.biUnion fun l : InstLiteral L A ↦ (πA l).poly.support.biUnion Finsupp.support) ∪
    (univ.biUnion fun l : InstLiteral L B ↦ (πB l).poly.support.biUnion Finsupp.support)
  let rHom := liftPolyHom
    fun x ↦ if hx : x ∈ Y then MvPolynomial.X ⟨x, hx⟩ else (0 : MvPolynomial ↥Y ℕ)
  let lHom := liftPolyHom fun y : ↥Y ↦ MvPolynomial.X y.1
  let πA' := πA.mapVal rHom; let πB' := πB.mapVal rHom
  let cB (q : NatPolySemiring ↥Y) := q.poly.support.sup q.poly.coeff
  let eB (q : NatPolySemiring ↥Y) := q.poly.support.sup fun d ↦ d.support.sup d
  set c := 1 + univ.sup (fun l ↦ cB (πA' l)) + univ.sup (fun l ↦ cB (πB' l))
  set e := 1 + univ.sup (fun l ↦ eB (πA' l)) + univ.sup (fun l ↦ eB (πB' l))
  have hbox {C : Type u} [Fintype (InstLiteral L C)] (π : Interp L C (NatPolySemiring ↥Y))
      (hcB : univ.sup (fun l ↦ cB (π l)) < c) (heB : univ.sup (fun l ↦ eB (π l)) < e) l :
      InNatPolyBox c e (π l) :=
    ⟨fun d ↦ (if hd : d ∈ (π l).poly.support then le_sup hd else by
        simp [MvPolynomial.notMem_support_iff.mp hd]).trans_lt ((le_sup (mem_univ l)).trans_lt hcB),
     fun d hd x ↦ (if hx : x ∈ d.support then (le_sup (f := (d : ↥Y → ℕ)) hx).trans
        (le_sup (f := fun d ↦ d.support.sup d) hd) else by
        simp [Finsupp.notMem_support_iff.mp hx]).trans_lt ((le_sup (mem_univ l)).trans_lt heB)⟩
  have hT := thm_complNX (m := m) (c := c) (e := e) (c₂ := 1 + Fintype.card A + Fintype.card B)
    (by omega) (by omega) (hbox πA' (by omega) (by omega)) (hbox πB' (by omega) (by omega))
    (by omega) (by omega) Fin.elim0 Fin.elim0
  have hπ_eq {C : Type u} [Fintype (InstLiteral L C)] (π : Interp L C (NatPolySemiring X))
      (hm : ∀ l d, d ∈ (π l).poly.support → ∀ x ∈ d.support, x ∈ Y) :
      (π.mapVal rHom).mapVal lHom = π := DFunLike.ext _ _ fun l ↦ NatPolySemiring.ext <| by
    let φ : MvPolynomial X ℕ →+* MvPolynomial X ℕ :=
      MvPolynomial.eval₂Hom MvPolynomial.C fun x ↦ if x ∈ Y then MvPolynomial.X x else 0
    have hcomp : (MvPolynomial.eval₂Hom MvPolynomial.C (fun y : ↥Y ↦ MvPolynomial.X y.1)).comp
        (MvPolynomial.eval₂Hom MvPolynomial.C fun x ↦
          if hx : x ∈ Y then MvPolynomial.X ⟨x, hx⟩ else (0 : MvPolynomial ↥Y ℕ)) = φ :=
      MvPolynomial.ringHom_ext (fun _ ↦ by simp [φ]) fun x ↦ by by_cases hx : x ∈ Y <;> simp [hx, φ]
    rw [Interp.mapVal_apply, Interp.mapVal_apply,
      show (lHom (rHom (π l))).poly = φ (π l).poly from RingHom.congr_fun hcomp _]
    conv_rhs => rw [← MvPolynomial.support_sum_monomial_coeff (π l).poly]
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff (π l).poly, map_sum]
    exact sum_congr rfl fun d hd ↦ by
      simp only [φ, MvPolynomial.monomial_eq, map_mul, map_prod, map_pow, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X', Finsupp.prod]
      exact congrArg (_ * ·) <| prod_congr rfl fun x hx ↦
        congrArg (· ^ d x) (ite_eq_left_iff.mpr fun h ↦ absurd (hm l d hd x hx) h)
  have hW : BGWin m (πA'.mapVal lHom) Fin.elim0 (πB'.mapVal lHom) Fin.elim0 := bgWin_of_localIso
    (fun hl ↦ let ⟨h1, h2⟩ := Interp.localIso_iff.mp hl; Interp.localIso_iff.mpr ⟨h1, fun l ↦ by
      simpa [Interp.mapVal_apply] using congrArg lHom (h2 l)⟩)
    (hT.1.mpr (hT.2.mpr ((Interp.rankEquivFin_def m πA' Fin.elim0 πB' Fin.elim0).mpr fun φ hqr ↦ by
      rw [← Interp.evalFin_comp, ← Interp.evalFin_comp,
        (Interp.rankEquivFin_def m πA Fin.elim0 πB Fin.elim0).mp hr φ hqr])))
  rwa [hπ_eq πA fun _ _ hd _ hx ↦ mem_union_left _ (mem_biUnion.mpr ⟨_, mem_univ _,
      mem_biUnion.mpr ⟨_, hd, hx⟩⟩),
    hπ_eq πB fun _ _ hd _ hx ↦ mem_union_right _ (mem_biUnion.mpr ⟨_, mem_univ _,
      mem_biUnion.mpr ⟨_, hd, hx⟩⟩)] at hW

/-- **Corollary `thm-soundcomplNNX`** on `ℕ`: `BG_m` is sound and complete for `≡_m`. -/
theorem thm_soundcomplNNX_nat (m : ℕ) :
    BGmSoundFin ℕ m ∧ BGmCompleteFin ℕ m := ⟨bgmSoundFin ℕ m, bgmCompleteFin_nat m⟩
/-- **Corollary `thm-soundcomplNNX`** on `ℕ[X]`: `BG_m` is sound and complete for `≡_m`. -/
theorem thm_soundcomplNNX_natPolySemiring {X : Type u} (m : ℕ) :
    BGmSoundFin (NatPolySemiring X) m ∧ BGmCompleteFin (NatPolySemiring X) m :=
  ⟨bgmSoundFin (NatPolySemiring X) m, bgmCompleteFin_natPolySemiring m⟩
theorem cgmCompleteFin_nat (n m : ℕ) : CGmCompleteFin ℕ n m :=
  fun _ _ _ _ _ _ _ _ _ πA πB hA hB hr ↦ (bgmCompleteFin_nat m πA πB hA hB hr).cgWin n
theorem gmCompleteFin_nat (m : ℕ) : GmCompleteFin ℕ m :=
  fun _ _ _ _ _ _ _ _ _ πA πB hA hB hr ↦ (bgmCompleteFin_nat m πA πB hA hB hr).efWin
theorem cgmCompleteFin_natPolySemiring {X : Type u} (n m : ℕ) :
    CGmCompleteFin (NatPolySemiring X) n m :=
  fun _ _ _ _ _ _ _ _ _ πA πB hA hB hr ↦ (bgmCompleteFin_natPolySemiring m πA πB hA hB hr).cgWin n
theorem gmCompleteFin_natPolySemiring {X : Type u} (m : ℕ) :
    GmCompleteFin (NatPolySemiring X) m :=
  fun _ _ _ _ _ _ _ _ _ πA πB hA hB hr ↦ (bgmCompleteFin_natPolySemiring m πA πB hA hB hr).efWin

end Papers.arxiv_2308_04910
