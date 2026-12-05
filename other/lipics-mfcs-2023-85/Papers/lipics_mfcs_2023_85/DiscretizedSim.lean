module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kei Uchizawa and Haruki Abe, "Exponential
   Lower Bounds for Threshold Circuits of Sub-Linear Depth and Energy", lipics-mfcs-2023-85, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2023.85. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2023_85.Defs
import Papers.lipics_mfcs_2023_85.CircuitBuilders
import CslibFrontier.Computability.Circuit.Depth
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Threshold-Circuit Simulation of Discretized Circuits (Section 5)

Formalizes the constructive threshold-circuit simulation behind Section 5 of Kei Uchizawa and
Haruki Abe, "Exponential Lower Bounds for Threshold Circuits of Sub-Linear Depth and Energy"
(LIPIcs MFCS 2023, `doi:10.4230/LIPIcs.MFCS.2023.85`).

Every `b`-bit discretized `(δ ∘ φ)`-circuit `C` whose activation `δ ∘ φ` has a silent range `I`
is simulated by a threshold circuit `c` replacing each internal gate `g` by:
1. two silent-range endpoint indicator gates `a_g^-, a_g^+`,
2. `L = ⌈log₂(2B + 2)⌉` greedy binary-extraction gates `q_{g, 0}, ..., q_{g, L - 1}`, and
3. `2B + 1` one-hot decoder gates `e_{g, m}`,
followed by a scaled copy of the top linear classifier `g^{clf}`.
-/

namespace Papers.lipics_mfcs_2023_85

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Elementary Binary Extraction and Sum-Splitting Helpers -/

private theorem natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private def bitAt (Q j : ℕ) : Bool := decide (Q / 2 ^ j % 2 = 1)
private theorem bitAt_eq_true_iff (Q j : ℕ) : bitAt Q j = true ↔ Q / 2 ^ j % 2 = 1 := by
  simp [bitAt]

private theorem bitAt_toNat_eq (Q j : ℕ) : (bitAt Q j).toNat = Q / 2 ^ j % 2 := by
  unfold bitAt
  rcases (by omega : Q / 2 ^ j % 2 = 0 ∨ Q / 2 ^ j % 2 = 1) with h | h <;> simp [h]

private theorem sum_bitAt_prefix_add_mod {L Q : ℕ} (hQ : Q < 2 ^ L) :
    ∀ r ≤ L,
      (∑ t ∈ Finset.range r, 2 ^ (L - 1 - t) * (bitAt Q (L - 1 - t)).toNat) +
        Q % 2 ^ (L - r) = Q := by
  intro r hr
  induction r with
  | zero => simp [Nat.mod_eq_of_lt hQ]
  | succ r ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hsplit : 2 ^ (L - 1 - r) * (bitAt Q (L - 1 - r)).toNat + Q % 2 ^ (L - (r + 1)) =
        Q % 2 ^ (L - r) := by
      rw [show L - (r + 1) = L - 1 - r by omega, show L - r = (L - 1 - r) + 1 by omega,
        pow_succ, bitAt_toNat_eq]
      have h3 : Q % (2 ^ (L - 1 - r) * 2) =
          Q % 2 ^ (L - 1 - r) + 2 ^ (L - 1 - r) * (Q / 2 ^ (L - 1 - r) % 2) := Nat.mod_mul
      omega
    rw [hsplit]; exact ih (by omega)

private theorem eq_of_bitAt_eq {L Q m : ℕ} (hQ : Q < 2 ^ L) (hm : m < 2 ^ L)
    (hbits : ∀ r : Fin L, bitAt Q (L - 1 - r.val) = bitAt m (L - 1 - r.val)) : Q = m := by
  have h1 := sum_bitAt_prefix_add_mod hQ L le_rfl
  have h2 := sum_bitAt_prefix_add_mod hm L le_rfl
  simp only [Nat.sub_self, pow_zero, Nat.mod_one, add_zero] at h1 h2
  rw [← h1, ← h2]
  exact Finset.sum_congr rfl fun t ht ↦ by rw [hbits ⟨t, Finset.mem_range.mp ht⟩]

private theorem two_pow_le_mod_iff_bitAt {L Q r : ℕ} (hr : r < L) :
    2 ^ (L - 1 - r) ≤ Q % 2 ^ (L - r) ↔ bitAt Q (L - 1 - r) = true := by
  rw [show L - r = (L - 1 - r) + 1 by omega, pow_succ, bitAt_eq_true_iff,
    show Q % (2 ^ (L - 1 - r) * 2) =
      Q % 2 ^ (L - 1 - r) + 2 ^ (L - 1 - r) * (Q / 2 ^ (L - 1 - r) % 2) from Nat.mod_mul]
  have hrem_lt : Q % 2 ^ (L - 1 - r) < 2 ^ (L - 1 - r) := Nat.mod_lt _ (Nat.two_pow_pos _)
  rcases (by omega : Q / 2 ^ (L - 1 - r) % 2 = 0 ∨ Q / 2 ^ (L - 1 - r) % 2 = 1) with h0 | h1
  · rw [h0, mul_zero, add_zero]; exact ⟨fun h ↦ (not_le_of_gt hrem_lt h).elim, fun h ↦ by omega⟩
  · rw [h1, mul_one]; exact ⟨fun _ ↦ rfl, fun _ ↦ Nat.le_add_left _ _⟩

private theorem sum_fin_block_split {base r : ℕ} (f : Fin (base + 2 + r) → ℝ) :
    (∑ j : Fin (base + 2 + r), f j) =
      (∑ j : Fin base, f ⟨j.val, by omega⟩) + f ⟨base, by omega⟩ + f ⟨base + 1, by omega⟩ +
      (∑ t : Fin r, f ⟨base + 2 + t.val, by omega⟩) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_two]
  have h1 : ∀ x : Fin base, Fin.castAdd r (Fin.castAdd 2 x) = ⟨x.val, by omega⟩ := fun _ ↦ rfl
  have h2 : Fin.castAdd r (Fin.natAdd base (0 : Fin 2)) = ⟨base, by omega⟩ := Fin.ext (by simp)
  have h3 : Fin.castAdd r (Fin.natAdd base (1 : Fin 2)) = ⟨base + 1, by omega⟩ := Fin.ext (by simp)
  have h4 : ∀ x : Fin r, Fin.natAdd (base + 2) x = ⟨base + 2 + x.val, by omega⟩ := fun _ ↦ rfl
  simp_rw [h1, h2, h3, h4]; ring

private theorem sum_fin_offset_split {L M : ℕ} (f : Fin (2 + L + M) → ℕ) :
    (∑ off : Fin (2 + L + M), f off) =
      (f ⟨0, by omega⟩ + f ⟨1, by omega⟩) +
      (∑ r : Fin L, f ⟨2 + r.val, by omega⟩) + (∑ m : Fin M, f ⟨2 + L + m.val, by omega⟩) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_two]
  have h0 : Fin.castAdd M (Fin.castAdd L (0 : Fin 2)) = ⟨0, by omega⟩ := rfl
  have h1 : Fin.castAdd M (Fin.castAdd L (1 : Fin 2)) = ⟨1, by omega⟩ := rfl
  have h2 : ∀ r : Fin L, Fin.castAdd M (Fin.natAdd 2 r) = ⟨2 + r.val, by omega⟩ := fun _ ↦ rfl
  have h3 : ∀ m : Fin M, Fin.natAdd (2 + L) m = ⟨2 + L + m.val, by omega⟩ := fun _ ↦ rfl
  simp_rw [h0, h1, h2, h3]

private theorem lt_depths_of_discretizedGateWeight_ne_zero {m g : ℕ}
    (p : Program discretizedSignature m g) {gate prior : Fin g}
    (hne : discretizedGateWeight p gate prior ≠ 0) : p.depths prior < p.depths gate := by
  rw [discretizedGateWeight_eq] at hne
  obtain ⟨a, ha, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hle := p.wireDepthsWith_lines_add_le (1 : discretizedSignature.Op → ℕ) gate a
  rw [(Finset.mem_filter.mp ha).2, Program.wireDepthsWith_gateWire, Program.depthsWith_one,
    Pi.one_apply] at hle
  exact hle

/-- Regrouping a sum over `j : Fin k` supported on one-hot decoder slots
`h * G + 2 + L + m` for `h < g_lim` and `m < M` into a double sum over `(h, m)`. -/
private theorem sum_fin_prior_onehot {tot G L M g_lim k : ℕ}
    (hG : G = 2 + L + M) (hk_lo : g_lim * G ≤ k) (hk_hi : k ≤ tot)
    (f : Fin tot → ℝ) (c : Fin g_lim → Fin M → ℝ) (w : Fin k → ℝ)
    (hw : ∀ j : Fin k,
      w j = if h : j.val / G < g_lim ∧ 2 + L ≤ j.val % G then
        c ⟨j.val / G, h.1⟩ ⟨j.val % G - (2 + L), by
          have hGpos : 0 < G := by omega
          have hlt : j.val % G < G := Nat.mod_lt j.val hGpos
          omega⟩
      else 0) :
    (∑ j : Fin k, w j * f ⟨j.val, lt_of_lt_of_le j.isLt hk_hi⟩) =
      ∑ h : Fin g_lim, ∑ m : Fin M,
        c h m * f ⟨h.val * G + 2 + L + m.val, by
          have hh : h.val + 1 ≤ g_lim := h.isLt
          have hm : m.val < M := m.isLt
          have hmul : (h.val + 1) * G ≤ g_lim * G := Nat.mul_le_mul_right G hh
          nlinarith⟩ := by
  rw [← Fintype.sum_prod_type']
  have hGpos : 0 < G := by omega
  let emb : Fin g_lim × Fin M → Fin k := fun p ↦
    ⟨p.1.val * G + 2 + L + p.2.val, by
      have hh : p.1.val + 1 ≤ g_lim := p.1.isLt
      have hm : p.2.val < M := p.2.isLt
      have hmul : (p.1.val + 1) * G ≤ g_lim * G := Nat.mul_le_mul_right G hh
      nlinarith⟩
  have hdiv_emb : ∀ p : Fin g_lim × Fin M, (emb p).val / G = p.1.val := fun p ↦ by
    dsimp only [emb]
    rw [show p.1.val * G + 2 + L + p.2.val = (2 + L + p.2.val) + p.1.val * G by omega,
      Nat.add_mul_div_right _ _ hGpos, Nat.div_eq_of_lt (by omega), zero_add]
  have hmod_emb : ∀ p : Fin g_lim × Fin M, (emb p).val % G = 2 + L + p.2.val := fun p ↦ by
    dsimp only [emb]
    rw [show p.1.val * G + 2 + L + p.2.val = (2 + L + p.2.val) + p.1.val * G by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  symm
  refine Finset.sum_of_injOn emb
    (fun p₁ _ p₂ _ heq ↦ by
      have hval := congrArg Fin.val heq
      have hfst : p₁.1 = p₂.1 := Fin.ext (by rw [← hdiv_emb p₁, hval, hdiv_emb p₂])
      have hsnd : p₁.2 = p₂.2 := Fin.ext (by
        have h1 := hmod_emb p₁; have h2 := hmod_emb p₂; rw [hval] at h1; omega)
      exact Prod.ext hfst hsnd)
    (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
    (fun j _ hnot ↦ by
      rw [hw j]
      split_ifs with hcond
      · exfalso
        have hmod : j.val % G < G := Nat.mod_lt j.val hGpos
        let p : Fin g_lim × Fin M := (⟨j.val / G, hcond.1⟩, ⟨j.val % G - (2 + L), by omega⟩)
        refine hnot ⟨p, Finset.mem_coe.mpr (Finset.mem_univ p), Fin.ext ?_⟩
        dsimp only [emb, p]
        have hdm := Nat.div_add_mod j.val G
        rw [mul_comm (j.val / G) G]; have := hcond.2; omega
      · simp)
    (fun p _ ↦ by
      rw [hw (emb p)]
      have h1 : (emb p).val / G < g_lim := by rw [hdiv_emb p]; exact p.1.isLt
      have h2 : 2 + L ≤ (emb p).val % G := by rw [hmod_emb p]; omega
      simp only [h1, h2, and_self, ↓reduceDIte]
      have hfst : (⟨(emb p).val / G, h1⟩ : Fin g_lim) = p.1 := Fin.ext (hdiv_emb p)
      have hsnd : (⟨(emb p).val % G - (2 + L), by
          have := Nat.mod_lt (emb p).val hGpos; omega⟩ : Fin M) = p.2 :=
        Fin.ext (by dsimp; rw [hmod_emb p]; omega)
      rw [hfst, hsnd])

/-! ### Simulation Context and Top-Level Threshold Program Construction -/

/-- Bundled fixed-point simulation data for a `bw`-bit discretized `(δ ∘ φ)`-circuit. -/
private structure SimCtx (n bw : ℕ) where
  C : DiscretizedCircuit n
  δ : ℝ → ℝ
  φ : ℝ → ℝ
  I : Set ℝ
  hn : 1 ≤ n
  hb : 1 ≤ bw
  q : ℕ
  hq1 : 1 ≤ q
  hq_le : q ≤ 2 ^ bw
  hδ_grid : ∀ r : ℝ, ∃ m : ℤ, m.natAbs ≤ 2 ^ bw ∧ δ r = (m : ℝ) / (q : ℝ)
  hsil_ord : I.OrdConnected
  hsil_iff : ∀ x : ℝ, (δ ∘ φ) x = 0 ↔ x ∈ I
  inNum : Fin C.internalSize → Fin (2 * n) → ℤ
  hinNum_le : ∀ g i, (inNum g i).natAbs ≤ 2 ^ bw
  hinNum_eq : ∀ g i, discretizedInputWeight C.internal g i = (inNum g i : ℝ) / (q : ℝ)
  gateNum : Fin C.internalSize → Fin C.internalSize → ℤ
  hgateNum_le : ∀ g h, (gateNum g h).natAbs ≤ 2 ^ bw
  hgateNum_eq : ∀ g h, discretizedGateWeight C.internal g h = (gateNum g h : ℝ) / (q : ℝ)
  hgateNum_zero : ∀ g h, discretizedGateWeight C.internal g h = 0 → gateNum g h = 0
  thrNum : Fin C.internalSize → ℤ
  hthrNum_le : ∀ g, (thrNum g).natAbs ≤ 2 ^ bw
  hthrNum_eq : ∀ g, (C.internal.lines g).op.threshold = (thrNum g : ℝ) / (q : ℝ)
  clfInNum : Fin (2 * n) → ℤ
  hclfInNum_le : ∀ i, (clfInNum i).natAbs ≤ 2 ^ bw
  hclfInNum_eq : ∀ i, C.clfInputWeight i = (clfInNum i : ℝ) / (q : ℝ)
  clfGateNum : Fin C.internalSize → ℤ
  hclfGateNum_le : ∀ h, (clfGateNum h).natAbs ≤ 2 ^ bw
  hclfGateNum_eq : ∀ h, C.clfGateWeight h = (clfGateNum h : ℝ) / (q : ℝ)
  valNum : Fin (2 * ((2 * n + C.internalSize + 1) * 2 ^ (2 * bw)) + 1) → ℤ
  hvalNum_le : ∀ m, (valNum m).natAbs ≤ 2 ^ bw
  hvalNum_eq : ∀ m,
    (δ ∘ φ) ((((m.val : ℤ) - (((2 * n + C.internalSize + 1) * 2 ^ (2 * bw) : ℕ) : ℤ) : ℤ) : ℝ) /
      ((q : ℝ) ^ 2)) = (valNum m : ℝ) / (q : ℝ)
  hasSil : Bool
  loSil : ℤ
  hiSil : ℤ
  hlo_le_hi : loSil ≤ hiSil
  hsil_char : ∀ z : ℤ,
    -(((2 * n + C.internalSize + 1) * 2 ^ (2 * bw) : ℕ) : ℤ) ≤ z →
    z ≤ (((2 * n + C.internalSize + 1) * 2 ^ (2 * bw) : ℕ) : ℤ) →
    (((z : ℝ) / ((q : ℝ) ^ 2)) ∈ I ↔ hasSil = true ∧ loSil ≤ z ∧ z ≤ hiSil)

namespace SimCtx

variable {n bw : ℕ}

private abbrev gCnt (ctx : SimCtx n bw) : ℕ := ctx.C.internalSize
private abbrev wVal (_ctx : SimCtx n bw) : ℕ := 2 ^ (2 * bw)
private abbrev B (ctx : SimCtx n bw) : ℕ := (2 * n + ctx.gCnt + 1) * ctx.wVal
private abbrev L (ctx : SimCtx n bw) : ℕ := Nat.clog 2 (2 * ctx.B + 2)
private abbrev M (ctx : SimCtx n bw) : ℕ := 2 * ctx.B + 1
private abbrev G (ctx : SimCtx n bw) : ℕ := 2 + ctx.L + ctx.M
private abbrev tot (ctx : SimCtx n bw) : ℕ := ctx.gCnt * ctx.G + 1

variable (ctx : SimCtx n bw)

private theorem hq_pos : (0 : ℝ) < (ctx.q : ℝ) := by
  exact_mod_cast (by have := ctx.hq1; omega : 0 < ctx.q)

private theorem hq2_pos : (0 : ℝ) < (ctx.q : ℝ) ^ 2 := by have := ctx.hq_pos; positivity

private theorem hwVal_eq : ctx.wVal = 2 ^ bw * 2 ^ bw := by dsimp only [wVal]; rw [two_mul, pow_add]

private theorem hwVal_ge4 : 4 ≤ ctx.wVal := by
  have h2b : 2 ≤ 2 ^ bw := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) ctx.hb
  rw [ctx.hwVal_eq]; nlinarith

private theorem hB_ge12 : 12 ≤ ctx.B := by
  have := ctx.hn; have := ctx.hwVal_ge4; dsimp only [B]; nlinarith

private theorem hM_lt_powL : ctx.M < 2 ^ ctx.L := by
  have := Nat.le_pow_clog (by decide : 1 < 2) (2 * ctx.B + 2); dsimp only [M, L]; omega

private theorem hwVal_le_powL : ctx.wVal ≤ 2 ^ ctx.L := by
  have h1 : ctx.wVal ≤ ctx.B := Nat.le_mul_of_pos_left ctx.wVal (by have := ctx.hn; omega)
  have h2 := ctx.hM_lt_powL; dsimp only [M] at h2; omega

private theorem hL_ge1 : 1 ≤ ctx.L := by
  by_contra h0
  have hL0 : ctx.L = 0 := by omega
  have h1 := ctx.hM_lt_powL; have h2 := ctx.hB_ge12; rw [hL0] at h1; dsimp only [M] at h1; omega

private theorem hG_pos : 0 < ctx.G := by dsimp only [G]; omega
private theorem hG_ge3 : 3 ≤ ctx.G := by have := ctx.hL_ge1; dsimp only [G]; omega

private theorem blk_lt_prod (g : Fin ctx.gCnt) {off : ℕ} (hoff : off < ctx.G) :
    g.val * ctx.G + off < ctx.gCnt * ctx.G := by
  have := Nat.mul_le_mul_right ctx.G g.isLt; nlinarith

private theorem blk_lt (g : Fin ctx.gCnt) {off : ℕ} (hoff : off < ctx.G) :
    g.val * ctx.G + off < ctx.tot := by have := ctx.blk_lt_prod g hoff; dsimp only [tot]; omega

private theorem blk_div (g : Fin ctx.gCnt) {off : ℕ} (hoff : off < ctx.G) :
    (g.val * ctx.G + off) / ctx.G = g.val := by
  rw [add_comm, Nat.add_mul_div_right _ _ ctx.hG_pos, Nat.div_eq_of_lt hoff, zero_add]

private theorem blk_mod (g : Fin ctx.gCnt) {off : ℕ} (hoff : off < ctx.G) :
    (g.val * ctx.G + off) % ctx.G = off := by
  rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff]

private theorem offQ_lt {r : ℕ} (hr : r < ctx.L) : 2 + r < ctx.G := by dsimp only [G]; omega
private theorem offE_lt (m : Fin ctx.M) : 2 + ctx.L + m.val < ctx.G := by
  have := m.isLt; dsimp only [G]; omega

private theorem blkQ_lt (g : Fin ctx.gCnt) {r : ℕ} (hr : r < ctx.L) :
    g.val * ctx.G + 2 + r < ctx.tot := by have := ctx.blk_lt g (ctx.offQ_lt hr); omega

private theorem blkE_lt (g : Fin ctx.gCnt) (m : Fin ctx.M) :
    g.val * ctx.G + 2 + ctx.L + m.val < ctx.tot := by have := ctx.blk_lt g (ctx.offE_lt m); omega

private theorem hqm_le_wVal {m : ℤ} (hm : m.natAbs ≤ 2 ^ bw) :
    ((ctx.q : ℤ) * m).natAbs ≤ ctx.wVal := by
  rw [Int.natAbs_mul, Int.natAbs_natCast, ctx.hwVal_eq]; exact Nat.mul_le_mul ctx.hq_le hm

private theorem hmm_le_wVal {m₁ m₂ : ℤ} (h1 : m₁.natAbs ≤ 2 ^ bw) (h2 : m₂.natAbs ≤ 2 ^ bw) :
    (m₁ * m₂).natAbs ≤ ctx.wVal := by
  rw [Int.natAbs_mul, ctx.hwVal_eq]; exact Nat.mul_le_mul h1 h2

private def priorWg (c_gate : Fin ctx.gCnt → ℤ) (g_lim : ℕ) (j : ℕ) : ℤ :=
  if h : j / ctx.G < g_lim ∧ 2 + ctx.L ≤ j % ctx.G then
    if hg : j / ctx.G < ctx.gCnt then
      c_gate ⟨j / ctx.G, hg⟩ * ctx.valNum ⟨j % ctx.G - (2 + ctx.L), by
        have hlt : j % ctx.G < ctx.G := Nat.mod_lt j ctx.hG_pos
        dsimp only [G, M, B, gCnt, wVal] at hlt ⊢; omega⟩
    else 0
  else 0

private def wx (k : Fin ctx.tot) (i : Fin (2 * n)) : ℤ :=
  if hk : k.val < ctx.gCnt * ctx.G then
    let g : Fin ctx.gCnt := ⟨k.val / ctx.G, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    let off := k.val % ctx.G
    if off = 0 then
      if ctx.hasSil then -((ctx.q : ℤ) * ctx.inNum g i) else 0
    else if off = 1 then
      if ctx.hasSil then (ctx.q : ℤ) * ctx.inNum g i else 0
    else if off < 2 + ctx.L then
      (ctx.q : ℤ) * ctx.inNum g i
    else 0
  else
    (ctx.q : ℤ) * ctx.clfInNum i

private def wg (k : Fin ctx.tot) (j : Fin k.val) : ℤ :=
  if hk : k.val < ctx.gCnt * ctx.G then
    let g : Fin ctx.gCnt := ⟨k.val / ctx.G, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    let off := k.val % ctx.G
    if off = 0 then
      if ctx.hasSil then -(ctx.priorWg (ctx.gateNum g) g.val j.val) else 0
    else if off = 1 then
      if ctx.hasSil then ctx.priorWg (ctx.gateNum g) g.val j.val else 0
    else if off < 2 + ctx.L then
      let r := off - 2
      if j.val < g.val * ctx.G then
        ctx.priorWg (ctx.gateNum g) g.val j.val
      else if j.val = g.val * ctx.G ∨ j.val = g.val * ctx.G + 1 then
        ((2 ^ ctx.L : ℕ) : ℤ)
      else if j.val < g.val * ctx.G + 2 + r then
        -((2 ^ (ctx.L - 1 - (j.val - (g.val * ctx.G + 2))) : ℕ) : ℤ)
      else 0
    else
      let m := off - (2 + ctx.L)
      if j.val = g.val * ctx.G ∨ j.val = g.val * ctx.G + 1 then
        1
      else if g.val * ctx.G + 2 ≤ j.val ∧ j.val < g.val * ctx.G + 2 + ctx.L then
        let t := j.val - (g.val * ctx.G + 2)
        if bitAt m (ctx.L - 1 - t) then 1 else -1
      else 0
  else
    ctx.priorWg ctx.clfGateNum ctx.gCnt j.val

private noncomputable def theta (k : Fin ctx.tot) : ℝ :=
  if hk : k.val < ctx.gCnt * ctx.G then
    let g : Fin ctx.gCnt := ⟨k.val / ctx.G, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    let off := k.val % ctx.G
    if off = 0 then
      if ctx.hasSil then ((1 - ctx.loSil : ℤ) : ℝ) - (((ctx.q : ℤ) * ctx.thrNum g : ℤ) : ℝ) else 1
    else if off = 1 then
      if ctx.hasSil then ((ctx.hiSil + 1 : ℤ) : ℝ) + (((ctx.q : ℤ) * ctx.thrNum g : ℤ) : ℝ) else 0
    else if off < 2 + ctx.L then
      let r := off - 2
      ((2 ^ (ctx.L - 1 - r) : ℕ) : ℝ) + ((2 ^ ctx.L : ℕ) : ℝ) - (ctx.B : ℝ) +
        (((ctx.q : ℤ) * ctx.thrNum g : ℤ) : ℝ)
    else
      let m := off - (2 + ctx.L)
      1 + ((Finset.univ.filter fun t : Fin ctx.L ↦ bitAt m (ctx.L - 1 - t.val) = true).card : ℝ)
  else
    ((ctx.q : ℝ) ^ 2) * ctx.C.clfThreshold

private noncomputable def prog : Program WeightedThreshold.signature (2 * n) ctx.tot :=
  buildSparseProgram (2 * n) ctx.tot ctx.wx ctx.wg ctx.theta

private noncomputable def circ : Circuit WeightedThreshold.signature (2 * n) 1 :=
  ⟨ctx.prog, fun _ ↦ .gate (Fin.last (ctx.gCnt * ctx.G))⟩

private def lvl (k : Fin ctx.tot) : ℕ :=
  if hk : k.val < ctx.gCnt * ctx.G then
    let g : Fin ctx.gCnt := ⟨k.val / ctx.G, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    let off := k.val % ctx.G
    let base := (ctx.C.internal.depths g - 1) * (ctx.L + 2)
    if off = 0 ∨ off = 1 then base + 1
    else if off < 2 + ctx.L then base + 2 + (off - 2)
    else base + ctx.L + 2
  else
    ctx.C.internal.depth * (ctx.L + 2) + 1

private theorem natAbs_priorWg_le (c_gate : Fin ctx.gCnt → ℤ) (hc : ∀ h, (c_gate h).natAbs ≤ 2 ^ bw)
    (g_lim j : ℕ) : (ctx.priorWg c_gate g_lim j).natAbs ≤ 2 ^ ctx.L := by
  unfold priorWg
  split_ifs
  · exact (ctx.hmm_le_wVal (hc _) (ctx.hvalNum_le _)).trans ctx.hwVal_le_powL
  · exact Nat.zero_le _
  · exact Nat.zero_le _

private theorem hasIntWeightsLe_prog : HasIntWeightsLe ctx.prog (2 ^ ctx.L) := by
  refine hasIntWeightsLe_buildSparseProgram ctx.wx ctx.wg ctx.theta (fun k i ↦ ?_) (fun k j ↦ ?_)
  · unfold wx; dsimp only
    split_ifs <;> first
      | exact Nat.zero_le _
      | (rw [Int.natAbs_neg]; exact (ctx.hqm_le_wVal (ctx.hinNum_le _ _)).trans ctx.hwVal_le_powL)
      | exact (ctx.hqm_le_wVal (ctx.hinNum_le _ _)).trans ctx.hwVal_le_powL
      | exact (ctx.hqm_le_wVal (ctx.hclfInNum_le _)).trans ctx.hwVal_le_powL
  · unfold wg; dsimp only
    split_ifs <;> first
      | exact Nat.zero_le _
      | exact Nat.one_le_pow ctx.L 2 (by decide)
      | (rw [Int.natAbs_neg]; exact ctx.natAbs_priorWg_le _ (ctx.hgateNum_le _) _ _)
      | exact ctx.natAbs_priorWg_le _ (ctx.hgateNum_le _) _ _
      | exact ctx.natAbs_priorWg_le _ ctx.hclfGateNum_le _ _
      | (rw [Int.natAbs_neg, Int.natAbs_natCast]; exact Nat.pow_le_pow_right (by decide) (by omega))
      | rw [Int.natAbs_natCast]

private theorem lvl_priorWg_le (g : Fin ctx.gCnt) (j : Fin ctx.tot)
    (hne : ctx.priorWg (ctx.gateNum g) g.val j.val ≠ 0) :
    ctx.lvl j ≤ (ctx.C.internal.depths g - 1) * (ctx.L + 2) := by
  unfold priorWg at hne
  have hj_cond : j.val / ctx.G < g.val ∧ 2 + ctx.L ≤ j.val % ctx.G := by
    by_contra hc; simp [hc] at hne
  have hh_lt : j.val / ctx.G < ctx.gCnt := lt_trans hj_cond.1 g.isLt
  let h : Fin ctx.gCnt := ⟨j.val / ctx.G, hh_lt⟩
  have hgn_ne : ctx.gateNum g h ≠ 0 := by
    intro h0
    simp only [hj_cond.1, hj_cond.2, and_self, ↓reduceDIte, hh_lt] at hne
    exact hne (by change ctx.gateNum g h * _ = 0; rw [h0, zero_mul])
  have hgw_ne : discretizedGateWeight ctx.C.internal g h ≠ 0 := fun h0 ↦
    hgn_ne (ctx.hgateNum_zero g h h0)
  have hdh_lt : ctx.C.internal.depths h < ctx.C.internal.depths g :=
    lt_depths_of_discretizedGateWeight_ne_zero ctx.C.internal hgw_ne
  have hdh_pos : 1 ≤ ctx.C.internal.depths h := ctx.C.internal.depths_pos h
  have hj_lt_tot : j.val < ctx.gCnt * ctx.G := by
    have hdm := Nat.div_add_mod j.val ctx.G
    have hmod := Nat.mod_lt j.val ctx.hG_pos
    have hmul : (j.val / ctx.G + 1) * ctx.G ≤ ctx.gCnt * ctx.G := Nat.mul_le_mul_right ctx.G hh_lt
    nlinarith
  unfold lvl; dsimp only
  simp only [hj_lt_tot, ↓reduceDIte]
  have hnot01 : ¬ (j.val % ctx.G = 0 ∨ j.val % ctx.G = 1) := by omega
  have hnotlt : ¬ (j.val % ctx.G < 2 + ctx.L) := by omega
  simp only [hnot01, hnotlt, ↓reduceIte]
  change (ctx.C.internal.depths h - 1) * (ctx.L + 2) + ctx.L + 2 ≤
    (ctx.C.internal.depths g - 1) * (ctx.L + 2)
  have hmul_eq : (ctx.C.internal.depths h - 1) * (ctx.L + 2) + ctx.L + 2 =
      ctx.C.internal.depths h * (ctx.L + 2) := by
    have := Nat.sub_add_cancel hdh_pos; nlinarith
  rw [hmul_eq]
  exact Nat.mul_le_mul_right (ctx.L + 2) (by omega)

private theorem depth_circ_le : ctx.circ.depth ≤ ctx.C.depth * (ctx.L + 2) := by
  have hlvl_pos : ∀ k : Fin ctx.tot, 1 ≤ ctx.lvl k := fun k ↦ by
    unfold lvl; dsimp only; split_ifs <;> omega
  have hlvl_edge : ∀ (k : Fin ctx.tot) (j : Fin k.val),
      ctx.wg k j ≠ 0 → ctx.lvl ⟨j.val, lt_trans j.isLt k.isLt⟩ < ctx.lvl k := by
    intro k j hne
    unfold wg at hne; dsimp only at hne
    by_cases hk : k.val < ctx.gCnt * ctx.G
    · have hg_lt : k.val / ctx.G < ctx.gCnt := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      let g : Fin ctx.gCnt := ⟨k.val / ctx.G, hg_lt⟩
      have hk_dm : g.val * ctx.G + k.val % ctx.G = k.val := by
        have := Nat.div_add_mod k.val ctx.G; rwa [mul_comm] at this
      by_cases hoff0 : k.val % ctx.G = 0
      · simp only [hk, ↓reduceDIte, hoff0, ↓reduceIte] at hne
        have hp_ne : ctx.priorWg (ctx.gateNum g) g.val j.val ≠ 0 := fun h0 ↦ by simp [g, h0] at hne
        have hle := ctx.lvl_priorWg_le g ⟨j.val, lt_trans j.isLt k.isLt⟩ hp_ne
        have hlvl_k : ctx.lvl k = (ctx.C.internal.depths g - 1) * (ctx.L + 2) + 1 := by
          unfold lvl; simp [hk, hoff0, g]
        omega
      · by_cases hoff1 : k.val % ctx.G = 1
        · simp only [hk, ↓reduceDIte, hoff1, ↓reduceIte] at hne
          have hp_ne : ctx.priorWg (ctx.gateNum g) g.val j.val ≠ 0 := fun h0 ↦ by
            simp [g, h0] at hne
          have hle := ctx.lvl_priorWg_le g ⟨j.val, lt_trans j.isLt k.isLt⟩ hp_ne
          have hlvl_k : ctx.lvl k = (ctx.C.internal.depths g - 1) * (ctx.L + 2) + 1 := by
            unfold lvl; simp [hk, hoff1, g]
          omega
        · have hsame_blk : ∀ (hlo : g.val * ctx.G ≤ j.val)
              (hhi : j.val - g.val * ctx.G < ctx.G)
              (hord : (k.val % ctx.G < 2 + ctx.L ∧ j.val - g.val * ctx.G < k.val % ctx.G) ∨
                (¬ k.val % ctx.G < 2 + ctx.L ∧ j.val - g.val * ctx.G < 2 + ctx.L)),
              ctx.lvl ⟨j.val, lt_trans j.isLt k.isLt⟩ < ctx.lvl k := fun hlo hhi hord ↦ by
            have hj_lt_tot : j.val < ctx.gCnt * ctx.G := lt_trans j.isLt hk
            have hj_eq : g.val * ctx.G + (j.val - g.val * ctx.G) = j.val := by omega
            have hj_div : j.val / ctx.G = g.val := by rw [← hj_eq]; exact ctx.blk_div g hhi
            have hj_mod : j.val % ctx.G = j.val - g.val * ctx.G := by
              conv_lhs => rw [← hj_eq]
              exact ctx.blk_mod g hhi
            unfold lvl; dsimp only
            simp only [hj_lt_tot, hk, ↓reduceDIte, hoff0, hoff1, or_self, ↓reduceIte]
            have hfg : (⟨j.val / ctx.G, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ :
                Fin ctx.gCnt) = g := Fin.ext hj_div
            have hfg_k : (⟨k.val / ctx.G, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ :
                Fin ctx.gCnt) = g := rfl
            rw [hfg, hfg_k, hj_mod]
            split_ifs <;> omega
          by_cases hoffL : k.val % ctx.G < 2 + ctx.L
          · simp only [hk, ↓reduceDIte, hoff0, hoff1, hoffL, ↓reduceIte] at hne
            by_cases hj_prev : j.val < g.val * ctx.G
            · simp only [g, hj_prev, ↓reduceIte] at hne
              have hle := ctx.lvl_priorWg_le g ⟨j.val, lt_trans j.isLt k.isLt⟩ hne
              have hlvl_k : ctx.lvl k =
                  (ctx.C.internal.depths g - 1) * (ctx.L + 2) + 2 + (k.val % ctx.G - 2) := by
                unfold lvl; simp [hk, hoff0, hoff1, hoffL, g]
              omega
            · have := Nat.mod_lt k.val ctx.hG_pos; have := j.isLt
              exact hsame_blk (by omega) (by omega) (Or.inl ⟨hoffL, by omega⟩)
          · simp only [hk, ↓reduceDIte, hoff0, hoff1, hoffL, ↓reduceIte] at hne
            have hj_in : g.val * ctx.G ≤ j.val ∧ j.val < g.val * ctx.G + 2 + ctx.L := by
              by_contra hc
              have h1 : ¬ (j.val = g.val * ctx.G ∨ j.val = g.val * ctx.G + 1) := by omega
              have h2 : ¬ (g.val * ctx.G + 2 ≤ j.val ∧ j.val < g.val * ctx.G + 2 + ctx.L) := by
                omega
              simp only [g, h1, h2, ↓reduceIte] at hne; exact hne rfl
            have : 2 + ctx.L < ctx.G := by dsimp only [G, M]; omega
            exact hsame_blk hj_in.1 (by omega) (Or.inr ⟨hoffL, by omega⟩)
    · have hj_lt_tot : j.val < ctx.gCnt * ctx.G := by
        have h1 := j.isLt; have h2 := k.isLt; dsimp only [tot] at h2; omega
      have hh_lt : j.val / ctx.G < ctx.gCnt := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      let h : Fin ctx.gCnt := ⟨j.val / ctx.G, hh_lt⟩
      have hdh_le := ctx.C.internal.depths_le_depth h
      have hdh_pos := ctx.C.internal.depths_pos h
      unfold lvl; dsimp only
      simp only [hj_lt_tot, hk, ↓reduceDIte]
      have htop_le : (ctx.C.internal.depths h - 1) * (ctx.L + 2) + ctx.L + 2 ≤
          ctx.C.internal.depth * (ctx.L + 2) := by
        have hmul_eq : (ctx.C.internal.depths h - 1) * (ctx.L + 2) + ctx.L + 2 =
            ctx.C.internal.depths h * (ctx.L + 2) := by
          have := Nat.sub_add_cancel hdh_pos; nlinarith
        rw [hmul_eq]; exact Nat.mul_le_mul_right (ctx.L + 2) hdh_le
      have hmod_lt : j.val % ctx.G < ctx.G := Nat.mod_lt j.val ctx.hG_pos
      change (if j.val % ctx.G = 0 ∨ j.val % ctx.G = 1 then
          (ctx.C.internal.depths h - 1) * (ctx.L + 2) + 1
        else if j.val % ctx.G < 2 + ctx.L then
          (ctx.C.internal.depths h - 1) * (ctx.L + 2) + 2 + (j.val % ctx.G - 2)
        else (ctx.C.internal.depths h - 1) * (ctx.L + 2) + ctx.L + 2) <
        ctx.C.internal.depth * (ctx.L + 2) + 1
      split_ifs <;> omega
  have hdepths_le := depths_buildSparseProgram_le ctx.wx ctx.wg ctx.theta ctx.lvl hlvl_pos hlvl_edge
  have hcirc_depth : ctx.circ.depth = ctx.prog.depths (Fin.last (ctx.gCnt * ctx.G)) :=
    circuit_depth_eq_of_output_eq_gate ctx.circ (g := Fin.last (ctx.gCnt * ctx.G)) rfl
  rw [hcirc_depth, DiscretizedCircuit.depth_eq_succ]
  have hlast_le : ctx.prog.depths (Fin.last (ctx.gCnt * ctx.G)) ≤
      ctx.lvl (Fin.last (ctx.gCnt * ctx.G)) := hdepths_le _
  have hlast_lvl :
      ctx.lvl (Fin.last (ctx.gCnt * ctx.G)) = ctx.C.internal.depth * (ctx.L + 2) + 1 := by
    unfold lvl; simp
  rw [hlast_lvl] at hlast_le
  have := ctx.hL_ge1; nlinarith

/-! ### Modular Gate-Block Evaluation Helpers -/

/-- Evaluation of the silent-range indicator pair `a_g^-, a_g^+` given the scaled potential sum. -/
private theorem eval_aMinus_aPlus (a y : BitString n) (g : Fin ctx.gCnt) (P_int : ℤ)
    (hP1 : -(ctx.B : ℤ) ≤ P_int) (hP2 : P_int ≤ (ctx.B : ℤ))
    (heval_g : ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y g =
      (ctx.δ ∘ ctx.φ) ((P_int : ℝ) / ((ctx.q : ℝ) ^ 2)))
    (hprior_sum : ∀ (k : Fin ctx.tot), g.val * ctx.G ≤ k.val →
      (∑ i : Fin (2 * n), (((ctx.q : ℤ) * ctx.inNum g i : ℤ) : ℝ) *
        ((combineInputs a y i).toNat : ℝ)) +
      (∑ j : Fin k.val, (ctx.priorWg (ctx.gateNum g) g.val j.val : ℝ) *
        ((ctx.prog.eval WeightedThreshold.interpretation (combineInputs a y)
          ⟨j.val, lt_trans j.isLt k.isLt⟩).toNat : ℝ)) =
      (P_int : ℝ) + (((ctx.q : ℤ) * ctx.thrNum g : ℤ) : ℝ)) :
    let ev := ctx.prog.eval WeightedThreshold.interpretation (combineInputs a y)
    (ev ⟨g.val * ctx.G, ctx.blk_lt g ctx.hG_pos⟩).toNat +
      (ev ⟨g.val * ctx.G + 1, ctx.blk_lt g (by have := ctx.hG_ge3; omega)⟩).toNat =
      if ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y g ≠ 0 then 1 else 0 := by
  let x := combineInputs a y
  let ev := ctx.prog.eval WeightedThreshold.interpretation x
  let k0 : Fin ctx.tot := ⟨g.val * ctx.G, ctx.blk_lt g ctx.hG_pos⟩
  let k1 : Fin ctx.tot := ⟨g.val * ctx.G + 1, ctx.blk_lt g (by have := ctx.hG_ge3; omega)⟩
  have hk0_lt : k0.val < ctx.gCnt * ctx.G := ctx.blk_lt_prod g ctx.hG_pos
  have hk1_lt : k1.val < ctx.gCnt * ctx.G := ctx.blk_lt_prod g (by have := ctx.hG_ge3; omega)
  have hk0_div : k0.val / ctx.G = g.val := Nat.mul_div_cancel g.val ctx.hG_pos
  have hk0_mod : k0.val % ctx.G = 0 := Nat.mul_mod_left g.val ctx.G
  have hk1_div : k1.val / ctx.G = g.val := ctx.blk_div g (by have := ctx.hG_ge3; omega)
  have hk1_mod : k1.val % ctx.G = 1 := ctx.blk_mod g (by have := ctx.hG_ge3; omega)
  have hactive_iff : ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y g ≠ 0 ↔
      ¬ (ctx.hasSil = true ∧ ctx.loSil ≤ P_int ∧ P_int ≤ ctx.hiSil) := by
    rw [heval_g, not_iff_not, ctx.hsil_iff, ctx.hsil_char P_int hP1 hP2]
  have ha_minus : ev k0 = if ctx.hasSil then decide (P_int < ctx.loSil) else false := by
    dsimp only [ev, prog]
    rw [eval_buildSparseProgram]
    have hfg : (⟨k0.val / ctx.G, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ : Fin ctx.gCnt) = g :=
      Fin.ext hk0_div
    by_cases hs : ctx.hasSil = true
    · simp only [hs, ↓reduceIte]
      have hwx0 : ∀ i, ctx.wx k0 i = -((ctx.q : ℤ) * ctx.inNum g i) := fun i ↦ by
        unfold wx; simp only [hk0_lt, ↓reduceDIte, hfg, hk0_mod, ↓reduceIte, hs]
      have hwg0 : ∀ j : Fin k0.val,
          ctx.wg k0 j = -(ctx.priorWg (ctx.gateNum g) g.val j.val) := fun j ↦ by
        unfold wg; simp only [hk0_lt, ↓reduceDIte, hk0_div, hk0_mod, ↓reduceIte, hs]
      have hθ0 : ctx.theta k0 =
          ((1 - ctx.loSil : ℤ) : ℝ) - (((ctx.q : ℤ) * ctx.thrNum g : ℤ) : ℝ) := by
        unfold theta; simp only [hk0_lt, ↓reduceDIte, hfg, hk0_mod, ↓reduceIte, hs]
      have hsum : (∑ i : Fin (2 * n), (((ctx.q : ℤ) * ctx.inNum g i : ℤ) : ℝ) * ((x i).toNat : ℝ)) +
          (∑ j : Fin k0.val, (ctx.priorWg (ctx.gateNum g) g.val j.val : ℝ) *
            (((buildSparseProgram (2 * n) ctx.tot ctx.wx ctx.wg ctx.theta).eval
              WeightedThreshold.interpretation x ⟨j.val, lt_trans j.isLt k0.isLt⟩).toNat : ℝ)) =
          (P_int : ℝ) + (((ctx.q : ℤ) * ctx.thrNum g : ℤ) : ℝ) := hprior_sum k0 le_rfl
      simp_rw [hwx0, hwg0, hθ0, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
      rw [← neg_add, hsum, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      constructor <;> intro h
      · have : (P_int : ℝ) ≤ (ctx.loSil : ℝ) - 1 := by push_cast at h; linarith
        have : P_int ≤ ctx.loSil - 1 := by exact_mod_cast this
        omega
      · have : (P_int : ℝ) ≤ (ctx.loSil : ℝ) - 1 := by
          exact_mod_cast (by omega : P_int ≤ ctx.loSil - 1)
        push_cast; linarith
    · have hs' : ctx.hasSil = false := Bool.eq_false_iff.mpr hs
      simp only [hs', Bool.false_eq_true, ↓reduceIte]
      have hwx0 : ∀ i, ctx.wx k0 i = 0 := fun i ↦ by unfold wx; simp [hk0_lt, hk0_mod, hs']
      have hwg0 : ∀ j : Fin k0.val, ctx.wg k0 j = 0 := fun j ↦ by
        unfold wg; simp [hk0_lt, hk0_mod, hs']
      have hθ0 : ctx.theta k0 = 1 := by unfold theta; simp [hk0_lt, hk0_mod, hs']
      simp_rw [hwx0, hwg0, hθ0]; norm_num
  have ha_plus : ev k1 = if ctx.hasSil then decide (ctx.hiSil < P_int) else true := by
    dsimp only [ev, prog]
    rw [eval_buildSparseProgram]
    have hfg : (⟨k1.val / ctx.G, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ : Fin ctx.gCnt) = g :=
      Fin.ext hk1_div
    by_cases hs : ctx.hasSil = true
    · simp only [hs, ↓reduceIte]
      have hwx1 : ∀ i, ctx.wx k1 i = (ctx.q : ℤ) * ctx.inNum g i := fun i ↦ by
        unfold wx; simp only [hk1_lt, ↓reduceDIte, hfg, hk1_mod, Nat.one_ne_zero, ↓reduceIte, hs]
      have hwg1 : ∀ j : Fin k1.val,
          ctx.wg k1 j = ctx.priorWg (ctx.gateNum g) g.val j.val := fun j ↦ by
        unfold wg
        simp only [hk1_lt, ↓reduceDIte, hk1_div, hk1_mod, Nat.one_ne_zero, ↓reduceIte, hs]
      have hθ1 : ctx.theta k1 =
          ((ctx.hiSil + 1 : ℤ) : ℝ) + (((ctx.q : ℤ) * ctx.thrNum g : ℤ) : ℝ) := by
        unfold theta; simp only [hk1_lt, ↓reduceDIte, hfg, hk1_mod, Nat.one_ne_zero, ↓reduceIte, hs]
      have hsum : (∑ i : Fin (2 * n), (((ctx.q : ℤ) * ctx.inNum g i : ℤ) : ℝ) * ((x i).toNat : ℝ)) +
          (∑ j : Fin k1.val, (ctx.priorWg (ctx.gateNum g) g.val j.val : ℝ) *
            (((buildSparseProgram (2 * n) ctx.tot ctx.wx ctx.wg ctx.theta).eval
              WeightedThreshold.interpretation x ⟨j.val, lt_trans j.isLt k1.isLt⟩).toNat : ℝ)) =
          (P_int : ℝ) + (((ctx.q : ℤ) * ctx.thrNum g : ℤ) : ℝ) :=
        hprior_sum k1 (by dsimp only [k1]; omega)
      simp_rw [hwx1, hwg1, hθ1]
      rw [hsum, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      constructor <;> intro h
      · have : (ctx.hiSil : ℝ) + 1 ≤ (P_int : ℝ) := by push_cast at h; linarith
        have : ctx.hiSil + 1 ≤ P_int := by exact_mod_cast this
        omega
      · have : (ctx.hiSil : ℝ) + 1 ≤ (P_int : ℝ) := by
          exact_mod_cast (by omega : ctx.hiSil + 1 ≤ P_int)
        push_cast; linarith
    · have hs' : ctx.hasSil = false := Bool.eq_false_iff.mpr hs
      simp only [hs', Bool.false_eq_true, ↓reduceIte]
      have hwx1 : ∀ i, ctx.wx k1 i = 0 := fun i ↦ by unfold wx; simp [hk1_lt, hk1_mod, hs']
      have hwg1 : ∀ j : Fin k1.val, ctx.wg k1 j = 0 := fun j ↦ by
        unfold wg; simp [hk1_lt, hk1_mod, hs']
      have hθ1 : ctx.theta k1 = 0 := by unfold theta; simp [hk1_lt, hk1_mod, hs']
      simp_rw [hwx1, hwg1, hθ1]; norm_num
  change (ev k0).toNat + (ev k1).toNat = _
  rw [ha_minus, ha_plus]; simp only [hactive_iff]
  have hlo_hi := ctx.hlo_le_hi
  cases hs : ctx.hasSil
  · simp
  · simp only [↓reduceIte, true_and]
    by_cases h1 : P_int < ctx.loSil
    · simp [h1, show ¬ (ctx.hiSil < P_int) by omega,
        show ¬ (ctx.loSil ≤ P_int ∧ P_int ≤ ctx.hiSil) by omega]
    · by_cases h2 : ctx.hiSil < P_int
      · simp [h1, h2, show ¬ (ctx.loSil ≤ P_int ∧ P_int ≤ ctx.hiSil) by omega]
      · simp [h1, h2, show ctx.loSil ≤ P_int ∧ P_int ≤ ctx.hiSil by omega]

/-- Evaluation of the `L` greedy binary-extraction gates `q_{g, r}` in block `g`. -/
private theorem eval_qBits (a y : BitString n) (g : Fin ctx.gCnt) (P_int : ℤ)
    (hP1 : -(ctx.B : ℤ) ≤ P_int) (hP2 : P_int ≤ (ctx.B : ℤ))
    (hprior_sum0 :
      (∑ i : Fin (2 * n), (((ctx.q : ℤ) * ctx.inNum g i : ℤ) : ℝ) *
        ((combineInputs a y i).toNat : ℝ)) +
      (∑ j : Fin (g.val * ctx.G), (ctx.priorWg (ctx.gateNum g) g.val j.val : ℝ) *
        ((ctx.prog.eval WeightedThreshold.interpretation (combineInputs a y)
          ⟨j.val, lt_trans j.isLt (ctx.blk_lt g ctx.hG_pos)⟩).toNat : ℝ)) =
      (P_int : ℝ) + (((ctx.q : ℤ) * ctx.thrNum g : ℤ) : ℝ))
    (ha_sum :
      let ev := ctx.prog.eval WeightedThreshold.interpretation (combineInputs a y)
      (ev ⟨g.val * ctx.G, ctx.blk_lt g ctx.hG_pos⟩).toNat +
        (ev ⟨g.val * ctx.G + 1, ctx.blk_lt g (by have := ctx.hG_ge3; omega)⟩).toNat =
        if ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y g ≠ 0 then 1 else 0) :
    ∀ r : Fin ctx.L,
      ctx.prog.eval WeightedThreshold.interpretation (combineInputs a y)
        ⟨g.val * ctx.G + 2 + r.val, ctx.blkQ_lt g r.isLt⟩ =
        if ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y g ≠ 0 then
          bitAt (P_int + (ctx.B : ℤ)).toNat (ctx.L - 1 - r.val) else false := by
  let x := combineInputs a y
  let ev := ctx.prog.eval WeightedThreshold.interpretation x
  let k0 : Fin ctx.tot := ⟨g.val * ctx.G, ctx.blk_lt g ctx.hG_pos⟩
  let k1 : Fin ctx.tot := ⟨g.val * ctx.G + 1, ctx.blk_lt g (by have := ctx.hG_ge3; omega)⟩
  let Q : ℕ := (P_int + (ctx.B : ℤ)).toNat
  have hQ_cast : (Q : ℤ) = P_int + (ctx.B : ℤ) := Int.toNat_of_nonneg (by omega)
  have hQ_castR : (Q : ℝ) = (P_int : ℝ) + (ctx.B : ℝ) := by exact_mod_cast hQ_cast
  have hQ_lt_M : Q < ctx.M := by dsimp only [M]; omega
  have hQ_lt_2L : Q < 2 ^ ctx.L := lt_trans hQ_lt_M ctx.hM_lt_powL
  suffices hmain : ∀ (r_val : ℕ) (hr : r_val < ctx.L),
      ev ⟨g.val * ctx.G + 2 + r_val, ctx.blkQ_lt g hr⟩ =
        if ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y g ≠ 0 then
          bitAt Q (ctx.L - 1 - r_val) else false from fun r ↦ hmain r.val r.isLt
  intro r_val
  induction r_val using Nat.strong_induction_on with
  | ind r_val ih_r =>
    intro hr
    let kr : Fin ctx.tot := ⟨g.val * ctx.G + 2 + r_val, ctx.blkQ_lt g hr⟩
    have hkr_lt : kr.val < ctx.gCnt * ctx.G := by
      have := ctx.blk_lt_prod g (ctx.offQ_lt hr); dsimp only [kr]; omega
    have hkr_div : kr.val / ctx.G = g.val := by
      have h := ctx.blk_div g (ctx.offQ_lt hr); dsimp only [kr]; rwa [add_assoc]
    have hkr_mod : kr.val % ctx.G = 2 + r_val := by
      have h := ctx.blk_mod g (ctx.offQ_lt hr); dsimp only [kr]; rwa [add_assoc]
    have hfg : (⟨kr.val / ctx.G, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ : Fin ctx.gCnt) = g :=
      Fin.ext hkr_div
    have hne0 : kr.val % ctx.G ≠ 0 := by omega
    have hne1 : kr.val % ctx.G ≠ 1 := by omega
    have hlt2L : kr.val % ctx.G < 2 + ctx.L := by omega
    have hr_sub : kr.val % ctx.G - 2 = r_val := by omega
    change ev kr = _
    dsimp only [ev, prog]
    rw [eval_buildSparseProgram]
    have hwx_r : ∀ i, ctx.wx kr i = (ctx.q : ℤ) * ctx.inNum g i := fun i ↦ by
      unfold wx; simp only [hkr_lt, ↓reduceDIte, hfg, hne0, hne1, hlt2L, ↓reduceIte]
    have hθ_r : ctx.theta kr = ((2 ^ (ctx.L - 1 - r_val) : ℕ) : ℝ) +
        ((2 ^ ctx.L : ℕ) : ℝ) - (ctx.B : ℝ) + (((ctx.q : ℤ) * ctx.thrNum g : ℤ) : ℝ) := by
      unfold theta; simp only [hkr_lt, ↓reduceDIte, hfg, hne0, hne1, hlt2L, ↓reduceIte, hr_sub]
    have hwg_r :
        (∑ j : Fin kr.val, (ctx.wg kr j : ℝ) *
          ((ev ⟨j.val, lt_trans j.isLt kr.isLt⟩).toNat : ℝ)) =
        (∑ j : Fin (g.val * ctx.G), (ctx.priorWg (ctx.gateNum g) g.val j.val : ℝ) *
          ((ev ⟨j.val, lt_trans j.isLt k0.isLt⟩).toNat : ℝ)) +
        ((2 ^ ctx.L : ℕ) : ℝ) * (((ev k0).toNat + (ev k1).toNat : ℕ) : ℝ) -
        ∑ t : Fin r_val, ((2 ^ (ctx.L - 1 - t.val) : ℕ) : ℝ) *
          ((ev ⟨g.val * ctx.G + 2 + t.val, ctx.blkQ_lt g (lt_trans t.isLt hr)⟩).toNat : ℝ) := by
      have hsp := sum_fin_block_split (base := g.val * ctx.G) (r := r_val)
        (fun j ↦ (ctx.wg kr j : ℝ) * ((ev ⟨j.val, lt_trans j.isLt kr.isLt⟩).toNat : ℝ))
      change (∑ j : Fin (g.val * ctx.G + 2 + r_val),
        (ctx.wg kr j : ℝ) * ((ev ⟨j.val, lt_trans j.isLt kr.isLt⟩).toNat : ℝ)) = _
      rw [hsp]
      have h1 : ∀ j : Fin (g.val * ctx.G),
          ctx.wg kr ⟨j.val, by dsimp only [kr]; omega⟩ =
            ctx.priorWg (ctx.gateNum g) g.val j.val := fun j ↦ by
        unfold wg
        have hlt : j.val < g.val * ctx.G := j.isLt
        simp only [hkr_lt, ↓reduceDIte, hkr_div, hne0, hne1, hlt2L, ↓reduceIte, hlt]
      have h2 : ctx.wg kr ⟨g.val * ctx.G, by dsimp only [kr]; omega⟩ = ((2 ^ ctx.L : ℕ) : ℤ) := by
        unfold wg
        simp only [hkr_lt, ↓reduceDIte, hkr_div, hne0, hne1, hlt2L, ↓reduceIte, lt_irrefl, true_or]
      have h3 : ctx.wg kr ⟨g.val * ctx.G + 1, by dsimp only [kr]; omega⟩ =
          ((2 ^ ctx.L : ℕ) : ℤ) := by
        unfold wg
        have hnot : ¬ (g.val * ctx.G + 1 < g.val * ctx.G) := by omega
        simp only [hkr_lt, ↓reduceDIte, hkr_div, hne0, hne1, hlt2L, ↓reduceIte, hnot, or_true]
      have h4 : ∀ t : Fin r_val,
          ctx.wg kr ⟨g.val * ctx.G + 2 + t.val, by dsimp only [kr]; omega⟩ =
            -((2 ^ (ctx.L - 1 - t.val) : ℕ) : ℤ) := fun t ↦ by
        unfold wg
        have hnot1 : ¬ (g.val * ctx.G + 2 + t.val < g.val * ctx.G) := by omega
        have hnot2 : ¬ (g.val * ctx.G + 2 + t.val = g.val * ctx.G ∨
          g.val * ctx.G + 2 + t.val = g.val * ctx.G + 1) := by omega
        have hlt_r : g.val * ctx.G + 2 + t.val < g.val * ctx.G + 2 + (kr.val % ctx.G - 2) := by
          rw [hr_sub]; omega
        simp only [hkr_lt, ↓reduceDIte, hkr_div, hne0, hne1, hlt2L, ↓reduceIte, hnot1, hnot2, hlt_r]
        have hsub : g.val * ctx.G + 2 + t.val - (g.val * ctx.G + 2) = t.val := by omega
        rw [hsub]
      simp_rw [h1, h2, h3, h4, Int.cast_neg, Int.cast_natCast, neg_mul,
        Finset.sum_neg_distrib, Nat.cast_add]
      ring
    simp_rw [hwx_r, hθ_r]
    change decide (_ ≤ (∑ i, (((ctx.q : ℤ) * ctx.inNum g i : ℤ) : ℝ) * ((x i).toNat : ℝ)) +
      (∑ j : Fin kr.val, (ctx.wg kr j : ℝ) *
        ((ev ⟨j.val, lt_trans j.isLt kr.isLt⟩).toNat : ℝ))) = _
    rw [hwg_r]
    have hsum_comb :
        (∑ i : Fin (2 * n), (((ctx.q : ℤ) * ctx.inNum g i : ℤ) : ℝ) * ((x i).toNat : ℝ)) +
        ((∑ j : Fin (g.val * ctx.G), (ctx.priorWg (ctx.gateNum g) g.val j.val : ℝ) *
          ((ev ⟨j.val, lt_trans j.isLt k0.isLt⟩).toNat : ℝ)) +
        ((2 ^ ctx.L : ℕ) : ℝ) * (((ev k0).toNat + (ev k1).toNat : ℕ) : ℝ) -
        ∑ t : Fin r_val, ((2 ^ (ctx.L - 1 - t.val) : ℕ) : ℝ) *
          ((ev ⟨g.val * ctx.G + 2 + t.val, ctx.blkQ_lt g (lt_trans t.isLt hr)⟩).toNat : ℝ)) =
        (P_int : ℝ) + (((ctx.q : ℤ) * ctx.thrNum g : ℤ) : ℝ) +
        ((2 ^ ctx.L : ℕ) : ℝ) * (((ev k0).toNat + (ev k1).toNat : ℕ) : ℝ) -
        ∑ t : Fin r_val, ((2 ^ (ctx.L - 1 - t.val) : ℕ) : ℝ) *
          ((ev ⟨g.val * ctx.G + 2 + t.val, ctx.blkQ_lt g (lt_trans t.isLt hr)⟩).toNat : ℝ) := by
      linarith
    rw [hsum_comb, ha_sum]
    by_cases hact : ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y g ≠ 0
    · simp only [hact, ne_eq, not_false_eq_true, ↓reduceIte, Nat.cast_one, mul_one]
      have hprev_eq :
          (∑ t : Fin r_val, ((2 ^ (ctx.L - 1 - t.val) : ℕ) : ℝ) *
            ((ev ⟨g.val * ctx.G + 2 + t.val, ctx.blkQ_lt g (lt_trans t.isLt hr)⟩).toNat : ℝ)) =
          ((∑ t ∈ Finset.range r_val,
            2 ^ (ctx.L - 1 - t) * (bitAt Q (ctx.L - 1 - t)).toNat : ℕ) : ℝ) := by
        rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have iht := ih_r t.val t.isLt (lt_trans t.isLt hr)
        simp only [hact, ne_eq, not_false_eq_true, ↓reduceIte] at iht
        rw [iht, Nat.cast_mul]
      rw [hprev_eq]
      have hrem := sum_bitAt_prefix_add_mod hQ_lt_2L r_val (le_of_lt hr)
      have hremR : (Q : ℝ) -
          ((∑ t ∈ Finset.range r_val,
            2 ^ (ctx.L - 1 - t) * (bitAt Q (ctx.L - 1 - t)).toNat : ℕ) : ℝ) =
          ((Q % 2 ^ (ctx.L - r_val) : ℕ) : ℝ) := by
        have : ((∑ t ∈ Finset.range r_val,
            2 ^ (ctx.L - 1 - t) * (bitAt Q (ctx.L - 1 - t)).toNat : ℕ) : ℝ) +
            ((Q % 2 ^ (ctx.L - r_val) : ℕ) : ℝ) = (Q : ℝ) := by exact_mod_cast hrem
        linarith
      rw [Bool.eq_iff_iff, decide_eq_true_iff, ← two_pow_le_mod_iff_bitAt hr]
      have hiffR : ((2 ^ (ctx.L - 1 - r_val) : ℕ) : ℝ) ≤ ((Q % 2 ^ (ctx.L - r_val) : ℕ) : ℝ) ↔
          2 ^ (ctx.L - 1 - r_val) ≤ Q % 2 ^ (ctx.L - r_val) := by exact_mod_cast Iff.rfl
      rw [← hiffR]
      constructor <;> intro h <;> linarith
    · simp only [hact, ↓reduceIte, Nat.cast_zero, mul_zero, add_zero]
      have hsum_nn : 0 ≤ ∑ t : Fin r_val, ((2 ^ (ctx.L - 1 - t.val) : ℕ) : ℝ) *
          ((ev ⟨g.val * ctx.G + 2 + t.val, ctx.blkQ_lt g (lt_trans t.isLt hr)⟩).toNat : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hQ_ltR : (Q : ℝ) < ((2 ^ ctx.L : ℕ) : ℝ) := by exact_mod_cast hQ_lt_2L
      have hpow_pos : (0 : ℝ) < ((2 ^ (ctx.L - 1 - r_val) : ℕ) : ℝ) := by positivity
      rw [decide_eq_false_iff_not]
      linarith

/-- Evaluation of the `M` one-hot decoder gates `e_{g, m}` in block `g`. -/
private theorem eval_oneHot (a y : BitString n) (g : Fin ctx.gCnt) (P_int : ℤ)
    (hP1 : -(ctx.B : ℤ) ≤ P_int) (hP2 : P_int ≤ (ctx.B : ℤ))
    (ha_sum :
      let ev := ctx.prog.eval WeightedThreshold.interpretation (combineInputs a y)
      (ev ⟨g.val * ctx.G, ctx.blk_lt g ctx.hG_pos⟩).toNat +
        (ev ⟨g.val * ctx.G + 1, ctx.blk_lt g (by have := ctx.hG_ge3; omega)⟩).toNat =
        if ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y g ≠ 0 then 1 else 0)
    (hq_eval : ∀ r : Fin ctx.L,
      ctx.prog.eval WeightedThreshold.interpretation (combineInputs a y)
        ⟨g.val * ctx.G + 2 + r.val, ctx.blkQ_lt g r.isLt⟩ =
        if ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y g ≠ 0 then
          bitAt (P_int + (ctx.B : ℤ)).toNat (ctx.L - 1 - r.val) else false) :
    ∀ m : Fin ctx.M,
      ctx.prog.eval WeightedThreshold.interpretation (combineInputs a y)
        ⟨g.val * ctx.G + 2 + ctx.L + m.val, ctx.blkE_lt g m⟩ =
        decide (ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y g ≠ 0 ∧
          m.val = (P_int + (ctx.B : ℤ)).toNat) := by
  intro m
  let x := combineInputs a y
  let ev := ctx.prog.eval WeightedThreshold.interpretation x
  let k0 : Fin ctx.tot := ⟨g.val * ctx.G, ctx.blk_lt g ctx.hG_pos⟩
  let k1 : Fin ctx.tot := ⟨g.val * ctx.G + 1, ctx.blk_lt g (by have := ctx.hG_ge3; omega)⟩
  let Q : ℕ := (P_int + (ctx.B : ℤ)).toNat
  have hQ_cast : (Q : ℤ) = P_int + (ctx.B : ℤ) := Int.toNat_of_nonneg (by omega)
  have hQ_lt_M : Q < ctx.M := by dsimp only [M]; omega
  have hQ_lt_2L : Q < 2 ^ ctx.L := lt_trans hQ_lt_M ctx.hM_lt_powL
  let km : Fin ctx.tot := ⟨g.val * ctx.G + 2 + ctx.L + m.val, ctx.blkE_lt g m⟩
  have hkm_lt : km.val < ctx.gCnt * ctx.G := by
    have := ctx.blk_lt_prod g (ctx.offE_lt m); dsimp only [km]; omega
  have hkm_div : km.val / ctx.G = g.val := by
    have h := ctx.blk_div g (ctx.offE_lt m)
    have heq : km.val = g.val * ctx.G + (2 + ctx.L + m.val) := by dsimp only [km]; omega
    rw [heq]; exact h
  have hkm_mod : km.val % ctx.G = 2 + ctx.L + m.val := by
    have h := ctx.blk_mod g (ctx.offE_lt m)
    have heq : km.val = g.val * ctx.G + (2 + ctx.L + m.val) := by dsimp only [km]; omega
    rw [heq]; exact h
  have hne0 : km.val % ctx.G ≠ 0 := by omega
  have hne1 : km.val % ctx.G ≠ 1 := by omega
  have hnotlt : ¬ (km.val % ctx.G < 2 + ctx.L) := by omega
  have hm_sub : km.val % ctx.G - (2 + ctx.L) = m.val := by omega
  change ev km = _
  dsimp only [ev, prog]
  rw [eval_buildSparseProgram]
  have hwx_m : ∀ i, ctx.wx km i = 0 := fun i ↦ by
    unfold wx; simp only [hkm_lt, ↓reduceDIte, hne0, hne1, hnotlt, ↓reduceIte]
  have hθ_m : ctx.theta km = 1 +
      ((Finset.univ.filter fun t : Fin ctx.L ↦
        bitAt m.val (ctx.L - 1 - t.val) = true).card : ℝ) := by
    unfold theta
    simp only [hkm_lt, ↓reduceDIte, hne0, hne1, hnotlt, ↓reduceIte, hm_sub]
  have hwg_m :
      (∑ j : Fin km.val, (ctx.wg km j : ℝ) *
        ((ev ⟨j.val, lt_trans j.isLt km.isLt⟩).toNat : ℝ)) =
      (((ev k0).toNat + (ev k1).toNat : ℕ) : ℝ) +
      ∑ t : Fin ctx.L,
        ((if bitAt m.val (ctx.L - 1 - t.val) then (1 : ℤ) else -1 : ℤ) : ℝ) *
          ((ev ⟨g.val * ctx.G + 2 + t.val, ctx.blkQ_lt g t.isLt⟩).toNat : ℝ) := by
    change (∑ j : Fin (g.val * ctx.G + 2 + ctx.L + m.val),
      (ctx.wg km j : ℝ) * ((ev ⟨j.val, lt_trans j.isLt km.isLt⟩).toNat : ℝ)) = _
    rw [Fin.sum_univ_add]
    have htail_zero : ∑ t : Fin m.val,
        (ctx.wg km (Fin.natAdd (g.val * ctx.G + 2 + ctx.L) t) : ℝ) *
          ((ev ⟨(Fin.natAdd (g.val * ctx.G + 2 + ctx.L) t).val,
            lt_trans (Fin.natAdd (g.val * ctx.G + 2 + ctx.L) t).isLt km.isLt⟩).toNat : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hwg0 : ctx.wg km (Fin.natAdd (g.val * ctx.G + 2 + ctx.L) t) = 0 := by
        unfold wg; dsimp only [Fin.natAdd]
        have h1 : ¬ (g.val * ctx.G + 2 + ctx.L + t.val = g.val * ctx.G ∨
          g.val * ctx.G + 2 + ctx.L + t.val = g.val * ctx.G + 1) := by omega
        have h2 : ¬ (g.val * ctx.G + 2 ≤ g.val * ctx.G + 2 + ctx.L + t.val ∧
          g.val * ctx.G + 2 + ctx.L + t.val < g.val * ctx.G + 2 + ctx.L) := by omega
        simp only [hkm_lt, ↓reduceDIte, hkm_div, hne0, hne1, hnotlt, ↓reduceIte, h1, h2]
      rw [hwg0, Int.cast_zero, zero_mul]
    rw [htail_zero, add_zero, sum_fin_block_split]
    have hprev_zero : ∑ j : Fin (g.val * ctx.G),
        (ctx.wg km ⟨j.val, by dsimp only [km]; omega⟩ : ℝ) *
          ((ev ⟨j.val, lt_trans j.isLt (ctx.blk_lt g ctx.hG_pos)⟩).toNat : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hwg0 : ctx.wg km ⟨j.val, by dsimp only [km]; omega⟩ = 0 := by
        unfold wg
        have h1 : ¬ (j.val = g.val * ctx.G ∨ j.val = g.val * ctx.G + 1) := by omega
        have h2 : ¬ (g.val * ctx.G + 2 ≤ j.val ∧ j.val < g.val * ctx.G + 2 + ctx.L) := by omega
        simp only [hkm_lt, ↓reduceDIte, hkm_div, hne0, hne1, hnotlt, ↓reduceIte, h1, h2]
      rw [hwg0, Int.cast_zero, zero_mul]
    have h0_one : ctx.wg km ⟨g.val * ctx.G, by dsimp only [km]; omega⟩ = 1 := by
      unfold wg; simp only [hkm_lt, ↓reduceDIte, hkm_div, hne0, hne1, hnotlt, ↓reduceIte, true_or]
    have h1_one : ctx.wg km ⟨g.val * ctx.G + 1, by dsimp only [km]; omega⟩ = 1 := by
      unfold wg; simp only [hkm_lt, ↓reduceDIte, hkm_div, hne0, hne1, hnotlt, ↓reduceIte, or_true]
    have hbits_w : ∀ t : Fin ctx.L,
        ctx.wg km ⟨g.val * ctx.G + 2 + t.val, by dsimp only [km]; omega⟩ =
          if bitAt m.val (ctx.L - 1 - t.val) then 1 else -1 := fun t ↦ by
      unfold wg
      have h1 : ¬ (g.val * ctx.G + 2 + t.val = g.val * ctx.G ∨
        g.val * ctx.G + 2 + t.val = g.val * ctx.G + 1) := by omega
      have h2 : g.val * ctx.G + 2 ≤ g.val * ctx.G + 2 + t.val ∧
        g.val * ctx.G + 2 + t.val < g.val * ctx.G + 2 + ctx.L := by omega
      have hsub : g.val * ctx.G + 2 + t.val - (g.val * ctx.G + 2) = t.val := by omega
      simp only [hkm_lt, ↓reduceDIte, hkm_div, hne0, hne1, hnotlt, ↓reduceIte, h1, h2, and_self,
        hm_sub, hsub]
    simp only [Fin.castAdd_mk]
    rw [hprev_zero, zero_add]
    simp_rw [h0_one, h1_one, hbits_w, Int.cast_one, one_mul, Nat.cast_add]; rfl
  simp_rw [hwx_m, hθ_m, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
  change decide (_ ≤ ∑ j : Fin km.val, (ctx.wg km j : ℝ) *
    ((ev ⟨j.val, lt_trans j.isLt km.isLt⟩).toNat : ℝ)) = _
  rw [hwg_m, ha_sum]
  by_cases hact : ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y g ≠ 0
  · simp only [hact, ne_eq, not_false_eq_true, ↓reduceIte, Nat.cast_one, true_and]
    have hterm_eq_q : ∀ t : Fin ctx.L,
        ((if bitAt m.val (ctx.L - 1 - t.val) then (1 : ℤ) else -1 : ℤ) : ℝ) *
          ((ev ⟨g.val * ctx.G + 2 + t.val, ctx.blkQ_lt g t.isLt⟩).toNat : ℝ) =
        ((if bitAt m.val (ctx.L - 1 - t.val) then (1 : ℤ) else -1 : ℤ) : ℝ) *
          ((bitAt Q (ctx.L - 1 - t.val)).toNat : ℝ) := fun t ↦ by
      dsimp only [ev, x]; rw [hq_eval t]
      simp only [hact, ne_eq, not_false_eq_true, ↓reduceIte]; rfl
    simp_rw [hterm_eq_q]
    let cap (t : Fin ctx.L) : ℝ := ((bitAt m.val (ctx.L - 1 - t.val)).toNat : ℝ)
    have hsum_cap : ∑ t : Fin ctx.L, cap t =
        ((Finset.univ.filter fun t : Fin ctx.L ↦
          bitAt m.val (ctx.L - 1 - t.val) = true).card : ℝ) := by
      dsimp only [cap]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun t _ ↦ by cases bitAt m.val (ctx.L - 1 - t.val) <;> simp
    have hle_cap : ∀ t : Fin ctx.L,
        ((if bitAt m.val (ctx.L - 1 - t.val) then (1 : ℤ) else -1 : ℤ) : ℝ) *
          ((bitAt Q (ctx.L - 1 - t.val)).toNat : ℝ) ≤ cap t := fun t ↦ by
      dsimp only [cap]
      cases bitAt m.val (ctx.L - 1 - t.val) <;> cases bitAt Q (ctx.L - 1 - t.val) <;> norm_num
    have heq_cap : ∀ t : Fin ctx.L,
        ((if bitAt m.val (ctx.L - 1 - t.val) then (1 : ℤ) else -1 : ℤ) : ℝ) *
          ((bitAt Q (ctx.L - 1 - t.val)).toNat : ℝ) = cap t ↔
          bitAt Q (ctx.L - 1 - t.val) = bitAt m.val (ctx.L - 1 - t.val) := fun t ↦ by
      dsimp only [cap]
      cases bitAt m.val (ctx.L - 1 - t.val) <;> cases bitAt Q (ctx.L - 1 - t.val) <;> simp
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    constructor
    · intro hge
      have hsum_eq : ∑ t : Fin ctx.L,
          ((if bitAt m.val (ctx.L - 1 - t.val) then (1 : ℤ) else -1 : ℤ) : ℝ) *
            ((bitAt Q (ctx.L - 1 - t.val)).toNat : ℝ) = ∑ t : Fin ctx.L, cap t :=
        le_antisymm (Finset.sum_le_sum fun t _ ↦ hle_cap t) (by linarith)
      rw [Finset.sum_eq_sum_iff_of_le (fun t _ ↦ hle_cap t)] at hsum_eq
      exact (eq_of_bitAt_eq hQ_lt_2L (lt_trans m.isLt ctx.hM_lt_powL)
        fun t ↦ (heq_cap t).mp (hsum_eq t (Finset.mem_univ t))).symm
    · intro hmQ
      have hsum_eq : ∑ t : Fin ctx.L,
          ((if bitAt m.val (ctx.L - 1 - t.val) then (1 : ℤ) else -1 : ℤ) : ℝ) *
            ((bitAt Q (ctx.L - 1 - t.val)).toNat : ℝ) = ∑ t : Fin ctx.L, cap t :=
        Finset.sum_congr rfl fun t _ ↦ (heq_cap t).mpr (by rw [hmQ])
      linarith
  · simp only [hact, ↓reduceIte, Nat.cast_zero, zero_add, false_and, decide_false]
    have hzero : ∑ t : Fin ctx.L,
        ((if bitAt m.val (ctx.L - 1 - t.val) then (1 : ℤ) else -1 : ℤ) : ℝ) *
          ((ev ⟨g.val * ctx.G + 2 + t.val, ctx.blkQ_lt g t.isLt⟩).toNat : ℝ) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by
        dsimp only [ev, x]; rw [hq_eval t]; simp only [hact, ↓reduceIte]; simp
    rw [hzero, decide_eq_false_iff_not]
    have hcard_nn : (0 : ℝ) ≤
        ((Finset.univ.filter fun t : Fin ctx.L ↦
          bitAt m.val (ctx.L - 1 - t.val) = true).card : ℝ) := Nat.cast_nonneg _
    linarith

/-- Block-wise evaluation invariant for `ctx.prog` on inputs `(a, y)`. -/
private theorem eval_blocks (a y : BitString n) :
    ∀ (idx : ℕ) (hidx : idx < ctx.gCnt),
    let g : Fin ctx.gCnt := ⟨idx, hidx⟩
    let ev := ctx.prog.eval WeightedThreshold.interpretation (combineInputs a y)
    ∃ (P_int : ℤ),
      -(ctx.B : ℤ) ≤ P_int ∧ P_int ≤ (ctx.B : ℤ) ∧
      let active : Prop := ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y g ≠ 0
      let Q : ℕ := (P_int + (ctx.B : ℤ)).toNat
      ((ev ⟨g.val * ctx.G, ctx.blk_lt g ctx.hG_pos⟩).toNat +
        (ev ⟨g.val * ctx.G + 1, ctx.blk_lt g (by have := ctx.hG_ge3; omega)⟩).toNat =
          if active then 1 else 0) ∧
      (∀ r : Fin ctx.L,
        ev ⟨g.val * ctx.G + 2 + r.val, ctx.blkQ_lt g r.isLt⟩ =
          if active then bitAt Q (ctx.L - 1 - r.val) else false) ∧
      (∀ m : Fin ctx.M,
        ev ⟨g.val * ctx.G + 2 + ctx.L + m.val, ctx.blkE_lt g m⟩ =
          decide (active ∧ m.val = Q)) ∧
      (∀ c_g : ℤ,
        (∑ m : Fin ctx.M, ((c_g * ctx.valNum m : ℤ) : ℝ) *
          ((ev ⟨g.val * ctx.G + 2 + ctx.L + m.val, ctx.blkE_lt g m⟩).toNat : ℝ)) =
          (ctx.q : ℝ) ^ 2 * ((c_g : ℝ) / (ctx.q : ℝ)) *
            ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y g) := by
  classical
  intro idx
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    intro hidx
    let g : Fin ctx.gCnt := ⟨idx, hidx⟩
    let x := combineInputs a y
    let ev := ctx.prog.eval WeightedThreshold.interpretation x
    have hih_trans : ∀ (h : Fin g.val) (c_h : ℤ),
        (∑ m : Fin ctx.M, ((c_h * ctx.valNum m : ℤ) : ℝ) *
          ((ev ⟨h.val * ctx.G + 2 + ctx.L + m.val,
            ctx.blkE_lt ⟨h.val, lt_trans h.isLt g.isLt⟩ m⟩).toNat : ℝ)) =
          (ctx.q : ℝ) ^ 2 * ((c_h : ℝ) / (ctx.q : ℝ)) *
            ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y ⟨h.val, lt_trans h.isLt g.isLt⟩ := by
      intro h c_h
      obtain ⟨_, _, _, _, _, _, htrans⟩ := ih h.val h.isLt (lt_trans h.isLt g.isLt)
      exact htrans c_h
    have hprior_num : ∀ h : Fin ctx.gCnt,
        ∃ m_h : ℤ, m_h.natAbs ≤ 2 ^ bw ∧
          ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y h = (m_h : ℝ) / (ctx.q : ℝ) := fun h ↦ by
      rw [DiscretizedCircuit.evalInternal_eq, eval_discretizedGate_eq]
      exact ctx.hδ_grid _
    choose prevNum hprevNum_le hprevNum_eq using hprior_num
    let P_int : ℤ :=
      (∑ i : Fin (2 * n), (ctx.q : ℤ) * ctx.inNum g i * ((x i).toNat : ℤ)) +
      (∑ h : Fin ctx.gCnt, if h < g then ctx.gateNum g h * prevNum h else 0) -
      (ctx.q : ℤ) * ctx.thrNum g
    have hP_bound : -(ctx.B : ℤ) ≤ P_int ∧ P_int ≤ (ctx.B : ℤ) := by
      have h1 : (∑ i : Fin (2 * n),
          (ctx.q : ℤ) * ctx.inNum g i * ((x i).toNat : ℤ)).natAbs ≤ 2 * n * ctx.wVal := by
        calc _ ≤ ∑ i : Fin (2 * n),
                ((ctx.q : ℤ) * ctx.inNum g i * ((x i).toNat : ℤ)).natAbs := natAbs_sum_le _ _
          _ ≤ ∑ _i : Fin (2 * n), ctx.wVal := Finset.sum_le_sum fun i _ ↦ by
              rw [Int.natAbs_mul, Int.natAbs_natCast]
              have hbit : (x i).toNat ≤ 1 := Bool.toNat_le _
              exact (Nat.mul_le_mul (ctx.hqm_le_wVal (ctx.hinNum_le g i)) hbit).trans (by omega)
          _ = 2 * n * ctx.wVal := by simp
      have h2 : (∑ h : Fin ctx.gCnt,
          if h < g then ctx.gateNum g h * prevNum h else 0).natAbs ≤ ctx.gCnt * ctx.wVal := by
        calc _ ≤ ∑ h : Fin ctx.gCnt,
                (if h < g then ctx.gateNum g h * prevNum h else 0 : ℤ).natAbs := natAbs_sum_le _ _
          _ ≤ ∑ _h : Fin ctx.gCnt, ctx.wVal := Finset.sum_le_sum fun h _ ↦ by
              split_ifs
              · exact ctx.hmm_le_wVal (ctx.hgateNum_le g h) (hprevNum_le h)
              · exact Nat.zero_le _
          _ = ctx.gCnt * ctx.wVal := by simp
      have h3 : ((ctx.q : ℤ) * ctx.thrNum g).natAbs ≤ ctx.wVal :=
        ctx.hqm_le_wVal (ctx.hthrNum_le g)
      have habs : P_int.natAbs ≤ ctx.B := by
        have hsub := Int.natAbs_sub_le
          ((∑ i : Fin (2 * n), (ctx.q : ℤ) * ctx.inNum g i * ((x i).toNat : ℤ)) +
            (∑ h : Fin ctx.gCnt, if h < g then ctx.gateNum g h * prevNum h else 0))
          ((ctx.q : ℤ) * ctx.thrNum g)
        have hadd := Int.natAbs_add_le
          (∑ i : Fin (2 * n), (ctx.q : ℤ) * ctx.inNum g i * ((x i).toNat : ℤ))
          (∑ h : Fin ctx.gCnt, if h < g then ctx.gateNum g h * prevNum h else 0)
        dsimp only [B]; nlinarith
      omega
    have hP_eq : (P_int : ℝ) / ((ctx.q : ℝ) ^ 2) =
        ((∑ i : Fin (2 * n),
            discretizedInputWeight ctx.C.internal g i * ((x i).toNat : ℝ)) +
          (∑ h : Fin ctx.gCnt,
            discretizedGateWeight ctx.C.internal g h * ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y h)) -
        (ctx.C.internal.lines g).op.threshold := by
      rw [div_eq_iff ctx.hq2_pos.ne']
      have hsum_in :
          ((∑ i : Fin (2 * n), (ctx.q : ℤ) * ctx.inNum g i * ((x i).toNat : ℤ) : ℤ) : ℝ) =
          (∑ i : Fin (2 * n),
            discretizedInputWeight ctx.C.internal g i * ((x i).toNat : ℝ)) *
            ((ctx.q : ℝ) ^ 2) := by
        rw [Finset.sum_mul]; push_cast
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ctx.hinNum_eq g i]; field_simp [ctx.hq_pos.ne']
      have hsum_gate :
          ((∑ h : Fin ctx.gCnt, if h < g then ctx.gateNum g h * prevNum h else 0 : ℤ) : ℝ) =
          (∑ h : Fin ctx.gCnt,
            discretizedGateWeight ctx.C.internal g h * ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y h) *
            ((ctx.q : ℝ) ^ 2) := by
        rw [Finset.sum_mul]; push_cast
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        by_cases hlt : h < g
        · simp only [hlt, ↓reduceIte]
          rw [ctx.hgateNum_eq g h, hprevNum_eq h]; field_simp [ctx.hq_pos.ne']
        · simp only [hlt, ↓reduceIte]
          rw [discretizedGateWeight_eq_zero_of_le ctx.C.internal g h (le_of_not_gt hlt)]; ring
      have hthr : (((ctx.q : ℤ) * ctx.thrNum g : ℤ) : ℝ) =
          (ctx.C.internal.lines g).op.threshold * ((ctx.q : ℝ) ^ 2) := by
        rw [ctx.hthrNum_eq g]; push_cast; field_simp [ctx.hq_pos.ne']
      dsimp only [P_int]; push_cast
      rw [sub_mul, add_mul, ← hsum_in, ← hsum_gate, ← hthr]; push_cast; ring
    have heval_g_eq : ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y g =
        (ctx.δ ∘ ctx.φ) ((P_int : ℝ) / ((ctx.q : ℝ) ^ 2)) := by
      rw [hP_eq, DiscretizedCircuit.evalInternal_eq, eval_discretizedGate_eq]
    have hprior_sum_eq : ∀ (k : Fin ctx.tot), g.val * ctx.G ≤ k.val →
        (∑ i : Fin (2 * n), (((ctx.q : ℤ) * ctx.inNum g i : ℤ) : ℝ) * ((x i).toNat : ℝ)) +
        (∑ j : Fin k.val, (ctx.priorWg (ctx.gateNum g) g.val j.val : ℝ) *
          ((ev ⟨j.val, lt_trans j.isLt k.isLt⟩).toNat : ℝ)) =
        (P_int : ℝ) + (((ctx.q : ℤ) * ctx.thrNum g : ℤ) : ℝ) := by
      intro k hk_lo
      have hreg := sum_fin_prior_onehot (tot := ctx.tot) (G := ctx.G) (L := ctx.L) (M := ctx.M)
        (g_lim := g.val) (k := k.val) rfl hk_lo (le_of_lt k.isLt)
        (fun t ↦ ((ev t).toNat : ℝ))
        (fun h m ↦ ((ctx.gateNum g ⟨h.val, lt_trans h.isLt g.isLt⟩ * ctx.valNum m : ℤ) : ℝ))
        (fun j ↦ (ctx.priorWg (ctx.gateNum g) g.val j.val : ℝ))
        (fun j ↦ by
          unfold priorWg
          split_ifs with h1 h2
          · rfl
          · exact (h2 (lt_trans h1.1 g.isLt)).elim
          · simp)
      rw [hreg]
      have hsum_h :
          (∑ h : Fin g.val, ∑ m : Fin ctx.M,
            ((ctx.gateNum g ⟨h.val, lt_trans h.isLt g.isLt⟩ * ctx.valNum m : ℤ) : ℝ) *
              ((ev ⟨h.val * ctx.G + 2 + ctx.L + m.val,
                ctx.blkE_lt ⟨h.val, lt_trans h.isLt g.isLt⟩ m⟩).toNat : ℝ)) =
          ∑ h : Fin ctx.gCnt,
            (ctx.q : ℝ) ^ 2 * (discretizedGateWeight ctx.C.internal g h *
              ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y h) := by
        have hstep1 :
            (∑ h : Fin g.val, ∑ m : Fin ctx.M,
              ((ctx.gateNum g ⟨h.val, lt_trans h.isLt g.isLt⟩ * ctx.valNum m : ℤ) : ℝ) *
                ((ev ⟨h.val * ctx.G + 2 + ctx.L + m.val,
                  ctx.blkE_lt ⟨h.val, lt_trans h.isLt g.isLt⟩ m⟩).toNat : ℝ)) =
            ∑ h : Fin g.val,
              (ctx.q : ℝ) ^ 2 *
                (discretizedGateWeight ctx.C.internal g ⟨h.val, lt_trans h.isLt g.isLt⟩ *
                  ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y ⟨h.val, lt_trans h.isLt g.isLt⟩) := by
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          have ht := hih_trans h (ctx.gateNum g ⟨h.val, lt_trans h.isLt g.isLt⟩)
          rw [← ctx.hgateNum_eq g ⟨h.val, lt_trans h.isLt g.isLt⟩] at ht
          simpa [mul_assoc] using ht
        rw [hstep1]
        refine Finset.sum_of_injOn
          (fun h : Fin g.val ↦ (⟨h.val, lt_trans h.isLt g.isLt⟩ : Fin ctx.gCnt))
          (fun h₁ _ h₂ _ heq ↦ Fin.ext (congrArg (Fin.val : Fin ctx.gCnt → ℕ) heq))
          (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
          (fun h _ hnot ↦ by
            have hge : g ≤ h := by
              by_contra hlt
              exact hnot ⟨⟨h.val, not_le.mp hlt⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
                Fin.ext rfl⟩
            rw [discretizedGateWeight_eq_zero_of_le ctx.C.internal g h hge, zero_mul, mul_zero])
          (fun _ _ ↦ rfl)
      rw [hsum_h, ← Finset.mul_sum]
      have hsum_in :
          (∑ i : Fin (2 * n), (((ctx.q : ℤ) * ctx.inNum g i : ℤ) : ℝ) * ((x i).toNat : ℝ)) =
          (ctx.q : ℝ) ^ 2 *
            (∑ i : Fin (2 * n),
              discretizedInputWeight ctx.C.internal g i * ((x i).toNat : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ctx.hinNum_eq g i]; push_cast; field_simp [ctx.hq_pos.ne']
      rw [hsum_in, ← mul_add]
      have hP_mul : (P_int : ℝ) =
          (ctx.q : ℝ) ^ 2 *
            (((∑ i : Fin (2 * n),
                discretizedInputWeight ctx.C.internal g i * ((x i).toNat : ℝ)) +
              (∑ h : Fin ctx.gCnt,
                discretizedGateWeight ctx.C.internal g h *
                  ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y h)) -
              (ctx.C.internal.lines g).op.threshold) := by
        rw [← hP_eq]; exact (mul_div_cancel₀ _ ctx.hq2_pos.ne').symm
      have hthr : (((ctx.q : ℤ) * ctx.thrNum g : ℤ) : ℝ) =
          (ctx.q : ℝ) ^ 2 * (ctx.C.internal.lines g).op.threshold := by
        rw [ctx.hthrNum_eq g]; push_cast; field_simp [ctx.hq_pos.ne']
      rw [hP_mul, hthr]; ring
    have ha_sum := ctx.eval_aMinus_aPlus a y g P_int hP_bound.1 hP_bound.2 heval_g_eq hprior_sum_eq
    have hq_eval := ctx.eval_qBits a y g P_int hP_bound.1 hP_bound.2
      (hprior_sum_eq ⟨g.val * ctx.G, ctx.blk_lt g ctx.hG_pos⟩ le_rfl) ha_sum
    have he_eval := ctx.eval_oneHot a y g P_int hP_bound.1 hP_bound.2 ha_sum hq_eval
    let Q : ℕ := (P_int + (ctx.B : ℤ)).toNat
    have hQ_cast : (Q : ℤ) = P_int + (ctx.B : ℤ) := Int.toNat_of_nonneg (by omega)
    have hQ_lt_M : Q < ctx.M := by dsimp only [M]; omega
    have htrans : ∀ c_g : ℤ,
        (∑ m : Fin ctx.M, ((c_g * ctx.valNum m : ℤ) : ℝ) *
          ((ev ⟨g.val * ctx.G + 2 + ctx.L + m.val, ctx.blkE_lt g m⟩).toNat : ℝ)) =
        (ctx.q : ℝ) ^ 2 * ((c_g : ℝ) / (ctx.q : ℝ)) * ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y g := by
      intro c_g
      by_cases hact : ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y g ≠ 0
      · let mQ : Fin ctx.M := ⟨Q, hQ_lt_M⟩
        rw [Finset.sum_eq_single mQ]
        · dsimp only [ev, x]; rw [he_eval mQ]
          simp only [mQ, Q, hact, ne_eq, not_false_eq_true, and_self, decide_true,
            Bool.toNat_true, Nat.cast_one, mul_one, Int.cast_mul]
          have hval_eq : (ctx.valNum mQ : ℝ) / (ctx.q : ℝ) =
              ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y g := by
            rw [← ctx.hvalNum_eq mQ, heval_g_eq]
            congr 1; dsimp only [mQ]; rw [hQ_cast]; push_cast; ring
          rw [← hval_eq]; field_simp [ctx.hq_pos.ne']; rfl
        · intro m _ hne
          dsimp only [ev, x]; rw [he_eval m]
          have hneq : m.val ≠ (P_int + (ctx.B : ℤ)).toNat := fun h ↦ hne (Fin.ext h)
          simp only [hneq, and_false, decide_false, Bool.toNat_false, Nat.cast_zero, mul_zero]
        · intro h; exact (h (Finset.mem_univ mQ)).elim
      · push Not at hact
        rw [hact, mul_zero]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        dsimp only [ev, x]; rw [he_eval m]; simp [hact]
    exact ⟨P_int, hP_bound.1, hP_bound.2, ha_sum, hq_eval, he_eval, htrans⟩

private theorem computes_circ : ComputesTwoPart ctx.circ (ctx.C.eval (ctx.δ ∘ ctx.φ)) := by
  rw [computesTwoPart_iff]
  intro a y
  rw [thresholdCircuitOutput_eq_gate (g := Fin.last (ctx.gCnt * ctx.G)) rfl]
  change ctx.prog.eval WeightedThreshold.interpretation (combineInputs a y)
    (Fin.last (ctx.gCnt * ctx.G)) = _
  dsimp only [prog]
  rw [eval_buildSparseProgram, DiscretizedCircuit.eval_eq]
  have hwx_top : ∀ i, ctx.wx (Fin.last (ctx.gCnt * ctx.G)) i = (ctx.q : ℤ) * ctx.clfInNum i :=
    fun i ↦ by unfold wx; simp
  have hwg_top : ∀ j : Fin (Fin.last (ctx.gCnt * ctx.G) : Fin ctx.tot).val,
      ctx.wg (Fin.last (ctx.gCnt * ctx.G)) j = ctx.priorWg ctx.clfGateNum ctx.gCnt j.val :=
    fun j ↦ by unfold wg; simp
  have hθ_top : ctx.theta (Fin.last (ctx.gCnt * ctx.G)) =
      ((ctx.q : ℝ) ^ 2) * ctx.C.clfThreshold := by
    unfold theta; simp
  simp_rw [hwx_top, hwg_top, hθ_top]
  have hreg := sum_fin_prior_onehot (tot := ctx.tot) (G := ctx.G) (L := ctx.L) (M := ctx.M)
    (g_lim := ctx.gCnt) (k := (Fin.last (ctx.gCnt * ctx.G) : Fin ctx.tot).val) rfl (by simp)
    (le_of_lt (Fin.last (ctx.gCnt * ctx.G) : Fin ctx.tot).isLt)
    (fun t ↦ ((ctx.prog.eval WeightedThreshold.interpretation (combineInputs a y) t).toNat : ℝ))
    (fun h m ↦ ((ctx.clfGateNum h * ctx.valNum m : ℤ) : ℝ))
    (fun j ↦ (ctx.priorWg ctx.clfGateNum ctx.gCnt j.val : ℝ))
    (fun j ↦ by
      unfold priorWg
      split_ifs with h1 h2
      · rfl
      · exact (h2 h1.1).elim
      · simp)
  change decide (_ ≤ _ +
    ∑ j : Fin (Fin.last (ctx.gCnt * ctx.G) : Fin ctx.tot).val,
      (ctx.priorWg ctx.clfGateNum ctx.gCnt j.val : ℝ) *
        ((ctx.prog.eval WeightedThreshold.interpretation (combineInputs a y)
          ⟨j.val, lt_trans j.isLt (Fin.last (ctx.gCnt * ctx.G) : Fin ctx.tot).isLt⟩).toNat : ℝ)) = _
  rw [hreg]
  have hsum_gate :
      (∑ h : Fin ctx.gCnt, ∑ m : Fin ctx.M,
        ((ctx.clfGateNum h * ctx.valNum m : ℤ) : ℝ) *
          ((ctx.prog.eval WeightedThreshold.interpretation (combineInputs a y)
            ⟨h.val * ctx.G + 2 + ctx.L + m.val, ctx.blkE_lt h m⟩).toNat : ℝ)) =
      (ctx.q : ℝ) ^ 2 * ∑ h : Fin ctx.gCnt,
        ctx.C.clfGateWeight h * ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y h := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    obtain ⟨_, _, _, _, _, _, htrans⟩ := ctx.eval_blocks a y h.val h.isLt
    have ht := htrans (ctx.clfGateNum h)
    rw [← ctx.hclfGateNum_eq h] at ht
    simpa [mul_assoc] using ht
  have hsum_in :
      (∑ i : Fin (2 * n),
        (((ctx.q : ℤ) * ctx.clfInNum i : ℤ) : ℝ) * ((combineInputs a y i).toNat : ℝ)) =
      (ctx.q : ℝ) ^ 2 * ∑ i : Fin (2 * n),
        ctx.C.clfInputWeight i * ((combineInputs a y i).toNat : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ctx.hclfInNum_eq i]; push_cast; field_simp [ctx.hq_pos.ne']
  rw [hsum_gate, hsum_in, ← mul_add, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  exact mul_le_mul_iff_right₀ ctx.hq2_pos

private theorem gateActivity_prog_le :
    WeightedThreshold.gateActivity ctx.prog ≤ ctx.C.energy (ctx.δ ∘ ctx.φ) * (ctx.L + 2) := by
  classical
  rw [WeightedThreshold.gateActivity_le_iff]
  intro x
  let a : BitString n := fun i ↦ x ((inputSplit n).symm (.inl i))
  let y : BitString n := fun i ↦ x ((inputSplit n).symm (.inr i))
  have hx_eq : x = combineInputs a y := by
    funext i
    obtain ⟨s, rfl⟩ := (inputSplit n).symm.surjective i
    cases s with
    | inl j => exact (combineInputs_inl a y j).symm
    | inr j => exact (combineInputs_inr a y j).symm
  rw [hx_eq]
  let ev := ctx.prog.eval WeightedThreshold.interpretation (combineInputs a y)
  change BitString.weight ev ≤ _
  rw [BitString.weight_eq_sum_toNat, Fin.sum_univ_castSucc]
  have hlast_eq : ev (Fin.last (ctx.gCnt * ctx.G)) = ctx.C.eval (ctx.δ ∘ ctx.φ) a y := by
    have hc := ctx.computes_circ.apply a y
    rw [thresholdCircuitOutput_eq_gate (g := Fin.last (ctx.gCnt * ctx.G)) rfl] at hc
    exact hc
  have hblk_sum :
      (∑ k : Fin (ctx.gCnt * ctx.G), (ev k.castSucc).toNat) =
      ∑ g : Fin ctx.gCnt, ∑ off : Fin ctx.G,
        (ev ⟨g.val * ctx.G + off.val, ctx.blk_lt g off.isLt⟩).toNat := by
    rw [← Fintype.sum_prod_type']
    rw [← (finProdFinEquiv (m := ctx.gCnt) (n := ctx.G)).sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 2; ext; simp [finProdFinEquiv]; ring
  rw [hblk_sum, hlast_eq]
  have hper_blk : ∀ g : Fin ctx.gCnt,
      (∑ off : Fin ctx.G, (ev ⟨g.val * ctx.G + off.val, ctx.blk_lt g off.isLt⟩).toNat) ≤
      if ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y g ≠ 0 then ctx.L + 2 else 0 := by
    rintro ⟨g_val, hg_lt⟩
    obtain ⟨P_int, hP1, hP2, ha_sum, hq_eval, he_eval, _⟩ := ctx.eval_blocks a y g_val hg_lt
    let Q : ℕ := (P_int + (ctx.B : ℤ)).toNat
    have hQ_lt : Q < ctx.M := by dsimp only [Q, M]; omega
    have hsplit_off := sum_fin_offset_split (L := ctx.L) (M := ctx.M)
      (fun off ↦ (ev ⟨g_val * ctx.G + off.val, ctx.blk_lt ⟨g_val, hg_lt⟩ off.isLt⟩).toNat)
    have hsplit_eq :
        (∑ off : Fin ctx.G,
          (ev ⟨g_val * ctx.G + off.val, ctx.blk_lt ⟨g_val, hg_lt⟩ off.isLt⟩).toNat) =
        ((ev ⟨g_val * ctx.G, ctx.blk_lt ⟨g_val, hg_lt⟩ ctx.hG_pos⟩).toNat +
          (ev ⟨g_val * ctx.G + 1,
            ctx.blk_lt ⟨g_val, hg_lt⟩ (by have := ctx.hG_ge3; omega)⟩).toNat) +
        (∑ r : Fin ctx.L,
          (ev ⟨g_val * ctx.G + 2 + r.val, ctx.blkQ_lt ⟨g_val, hg_lt⟩ r.isLt⟩).toNat) +
        (∑ m : Fin ctx.M,
          (ev ⟨g_val * ctx.G + 2 + ctx.L + m.val, ctx.blkE_lt ⟨g_val, hg_lt⟩ m⟩).toNat) := by
      rw [hsplit_off]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun r _ ↦ by congr 2; ext; dsimp; omega
      · refine Finset.sum_congr rfl fun m _ ↦ by congr 2; ext; dsimp; omega
    rw [hsplit_eq]; dsimp only [ev]; rw [ha_sum]
    by_cases hact : ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y ⟨g_val, hg_lt⟩ ≠ 0
    · simp only [hact, ne_eq, not_false_eq_true, ↓reduceIte]
      have hq_le : (∑ r : Fin ctx.L,
          (ctx.prog.eval WeightedThreshold.interpretation (combineInputs a y)
            ⟨g_val * ctx.G + 2 + r.val, ctx.blkQ_lt ⟨g_val, hg_lt⟩ r.isLt⟩).toNat) ≤ ctx.L := by
        calc _ ≤ ∑ _r : Fin ctx.L, 1 := Finset.sum_le_sum fun r _ ↦ Bool.toNat_le _
          _ = ctx.L := by simp
      have he_eq : (∑ m : Fin ctx.M,
          (ctx.prog.eval WeightedThreshold.interpretation (combineInputs a y)
            ⟨g_val * ctx.G + 2 + ctx.L + m.val, ctx.blkE_lt ⟨g_val, hg_lt⟩ m⟩).toNat) = 1 := by
        let mQ : Fin ctx.M := ⟨Q, hQ_lt⟩
        rw [Finset.sum_eq_single mQ]
        · rw [he_eval mQ]; simp [mQ, Q, hact]
        · intro m _ hne; rw [he_eval m]
          have hneq : m.val ≠ (P_int + (ctx.B : ℤ)).toNat := fun h ↦ hne (Fin.ext h)
          simp only [hneq, and_false, decide_false, Bool.toNat_false]
        · intro h; exact (h (Finset.mem_univ mQ)).elim
      omega
    · simp only [hact, ↓reduceIte, zero_add]
      have hq_zero : (∑ r : Fin ctx.L,
          (ctx.prog.eval WeightedThreshold.interpretation (combineInputs a y)
            ⟨g_val * ctx.G + 2 + r.val, ctx.blkQ_lt ⟨g_val, hg_lt⟩ r.isLt⟩).toNat) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by rw [hq_eval r]; simp only [hact, ↓reduceIte]; rfl
      have he_zero : (∑ m : Fin ctx.M,
          (ctx.prog.eval WeightedThreshold.interpretation (combineInputs a y)
            ⟨g_val * ctx.G + 2 + ctx.L + m.val, ctx.blkE_lt ⟨g_val, hg_lt⟩ m⟩).toNat) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by rw [he_eval m]; simp [hact]
      omega
  have hblk_le :
      (∑ g : Fin ctx.gCnt, ∑ off : Fin ctx.G,
        (ev ⟨g.val * ctx.G + off.val, ctx.blk_lt g off.isLt⟩).toNat) ≤
      (Finset.univ.filter fun g : Fin ctx.gCnt ↦
        ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y g ≠ 0).card * (ctx.L + 2) := by
    calc _ ≤ ∑ g : Fin ctx.gCnt,
          if ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y g ≠ 0 then ctx.L + 2 else 0 :=
          Finset.sum_le_sum fun g _ ↦ hper_blk g
      _ = (Finset.univ.filter fun g : Fin ctx.gCnt ↦
            ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y g ≠ 0).card * (ctx.L + 2) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  have hE_le :
      (Finset.univ.filter fun g : Fin ctx.gCnt ↦
        ctx.C.evalInternal (ctx.δ ∘ ctx.φ) a y g ≠ 0).card +
        (ctx.C.eval (ctx.δ ∘ ctx.φ) a y).toNat ≤ ctx.C.energy (ctx.δ ∘ ctx.φ) :=
    (DiscretizedCircuit.energy_le_iff.mp le_rfl) a y
  have htop_le : (ctx.C.eval (ctx.δ ∘ ctx.φ) a y).toNat ≤
      (ctx.C.eval (ctx.δ ∘ ctx.φ) a y).toNat * (ctx.L + 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  nlinarith

end SimCtx

/-! ### Main Simulation Theorem -/

public section

/-- **Threshold-circuit simulation of discretized circuits**: every `b`-bit discretized
`(δ ∘ φ)`-circuit `C` on `2n` variables (`1 ≤ n`, `1 ≤ b`) whose activation `δ ∘ φ` has a silent
range `I` is computed by a threshold circuit `c` with `B = (2 * n + C.internalSize + 1) * 2^(2b)`
and `L = Nat.clog 2 (2 * B + 2)` satisfying:
- `c.size = C.internalSize * (2 + L + (2 * B + 1)) + 1`,
- `c.depth ≤ C.depth * (L + 2)`,
- `gateActivity c.program ≤ C.energy (δ ∘ φ) * (L + 2)`,
- `HasIntWeightsLe c.program (2 ^ L)`, and
- `ComputesTwoPart c (C.eval (δ ∘ φ))`. -/
theorem exists_thresholdCircuit_simulating_discretized {n b : ℕ}
    (C : DiscretizedCircuit n) (δ φ : ℝ → ℝ) (I : Set ℝ)
    (hn : 1 ≤ n) (hb : 1 ≤ b)
    (hdisc : IsBitwidthDiscretizer δ b)
    (hC : C.IsDiscretizedBy δ)
    (hsil : HasSilentRange (δ ∘ φ) I) :
    let B := (2 * n + C.internalSize + 1) * 2 ^ (2 * b)
    let L := Nat.clog 2 (2 * B + 2)
    ∃ c : Circuit WeightedThreshold.signature (2 * n) 1,
      c.size = C.internalSize * (2 + L + (2 * B + 1)) + 1 ∧
      c.depth ≤ C.depth * (L + 2) ∧
      WeightedThreshold.gateActivity c.program ≤ C.energy (δ ∘ φ) * (L + 2) ∧
      HasIntWeightsLe c.program (2 ^ L) ∧
      ComputesTwoPart c (C.eval (δ ∘ φ)) := by
  classical
  obtain ⟨q, hq1, hq_le, hδ_grid⟩ := isBitwidthDiscretizer_iff.mp hdisc
  have hC' := DiscretizedCircuit.isDiscretizedBy_iff.mp hC
  have hsil' := hasSilentRange_iff.mp hsil
  have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    positivity
  let B := (2 * n + C.internalSize + 1) * 2 ^ (2 * b)
  have hex_num : ∀ v : ℝ, v ∈ Set.range δ →
      ∃ m : ℤ, m.natAbs ≤ 2 ^ b ∧ v = (m : ℝ) / (q : ℝ) ∧ (v = 0 → m = 0) := by
    intro v hv
    by_cases hv0 : v = 0
    · exact ⟨0, Nat.zero_le _, by simp [hv0], fun _ ↦ rfl⟩
    · obtain ⟨r, rfl⟩ := hv
      obtain ⟨m, hm_le, hm_eq⟩ := hδ_grid r
      exact ⟨m, hm_le, hm_eq, fun h ↦ (hv0 h).elim⟩
  choose inNum hinNum_le hinNum_eq _ using
    fun g i ↦ hex_num _ ((hC'.1 g).1 i)
  choose gateNum hgateNum_le hgateNum_eq hgateNum_zero using
    fun g h ↦ hex_num _ ((hC'.1 g).2.1 h)
  choose thrNum hthrNum_le hthrNum_eq _ using fun g ↦ hex_num _ (hC'.1 g).2.2
  choose clfInNum hclfInNum_le hclfInNum_eq _ using fun i ↦ hex_num _ (hC'.2.1 i)
  choose clfGateNum hclfGateNum_le hclfGateNum_eq _ using fun h ↦ hex_num _ (hC'.2.2 h)
  choose valNum hvalNum_le hvalNum_eq _ using fun (m : Fin (2 * B + 1)) ↦
    hex_num ((δ ∘ φ) ((((m.val : ℤ) - (B : ℤ) : ℤ) : ℝ) / ((q : ℝ) ^ 2)))
      ⟨φ ((((m.val : ℤ) - (B : ℤ) : ℤ) : ℝ) / ((q : ℝ) ^ 2)), rfl⟩
  let silentSet : Finset ℤ :=
    (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter (fun z ↦ ((z : ℝ) / ((q : ℝ) ^ 2)) ∈ I)
  let hasSil : Bool := decide silentSet.Nonempty
  let loSil : ℤ := if h : silentSet.Nonempty then silentSet.min' h else 0
  let hiSil : ℤ := if h : silentSet.Nonempty then silentSet.max' h else 0
  have hlo_le_hi : loSil ≤ hiSil := by
    dsimp only [loSil, hiSil]
    split_ifs with h
    · exact Finset.min'_le _ _ (Finset.max'_mem _ h)
    · exact le_rfl
  have hsil_char : ∀ z : ℤ, -(B : ℤ) ≤ z → z ≤ (B : ℤ) →
      (((z : ℝ) / ((q : ℝ) ^ 2)) ∈ I ↔ hasSil = true ∧ loSil ≤ z ∧ z ≤ hiSil) := by
    intro z hlo hhi
    dsimp only [hasSil, loSil, hiSil]
    by_cases hne : silentSet.Nonempty
    · simp only [hne, decide_true, ↓reduceDIte, true_and]
      refine ⟨fun hzI ↦ ?_, fun ⟨hz1, hz2⟩ ↦ ?_⟩
      · have hmem : z ∈ silentSet := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hzI⟩
        exact ⟨Finset.min'_le _ _ hmem, Finset.le_max' _ _ hmem⟩
      · exact hsil'.1.out (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
          (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
          ⟨div_le_div_of_nonneg_right (by exact_mod_cast hz1) hq2_pos.le,
           div_le_div_of_nonneg_right (by exact_mod_cast hz2) hq2_pos.le⟩
    · simp only [hne, decide_false, Bool.false_eq_true, false_and, iff_false]
      exact fun hzI ↦ hne ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hzI⟩⟩
  let ctx : SimCtx n b :=
    { C, δ, φ, I, hn, hb, q, hq1, hq_le, hδ_grid, hsil_ord := hsil'.1, hsil_iff := hsil'.2,
      inNum, hinNum_le, hinNum_eq, gateNum, hgateNum_le, hgateNum_eq, hgateNum_zero,
      thrNum, hthrNum_le, hthrNum_eq, clfInNum, hclfInNum_le, hclfInNum_eq,
      clfGateNum, hclfGateNum_le, hclfGateNum_eq, valNum, hvalNum_le, hvalNum_eq,
      hasSil, loSil, hiSil, hlo_le_hi, hsil_char }
  exact ⟨ctx.circ, rfl, ctx.depth_circ_le, ctx.gateActivity_prog_le,
    ctx.hasIntWeightsLe_prog, ctx.computes_circ⟩

end

end Papers.lipics_mfcs_2023_85
