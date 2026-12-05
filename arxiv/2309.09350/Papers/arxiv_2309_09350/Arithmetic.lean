module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Bagherimehrab, Alan Aspuru-Guzik,
   "Efficient Quantum Algorithm for All Quantum Wavelet Transforms", arXiv:2309.09350,
   https://arxiv.org/abs/2309.09350, DOI: https://doi.org/10.1088/2058-9565/ad3d7f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09350.TtkAdder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Borrowed-Qubit Incrementers & Unequal-Width Modular Arithmetic (`arXiv:2309.09350`)

Built on top of the zero-ancilla TTK09 adder/subtractor/carry primitives (`TtkAdder.lean`), this
module constructs and verifies:

* `decBorrCodes`, `incBorrCodes`, `ctrlDecCodes`, `ctrlIncCodes`: zero-ancilla `k`-bit
  uncontrolled/controlled incrementers and decrementers using `k` dirty borrowed qubits (`O(k)`
  `{NOT, CNOT, Toffoli}` gates).
* `mctOneBorrAny`: general `c`-controlled NOT using 1 dirty borrowed qubit for all `c ≥ 0`.
* `ctrlInc1BorrCodes`: zero-ancilla `r`-bit controlled incrementer using **1** dirty borrowed
  qubit (`≤ 50 r` gates) via split-in-half + 5-step dirty-trigger increment.
* `addMToNCodes` & `subMToNCodes`: zero-ancilla `m`-bit-to-`n`-bit (`1 ≤ m ≤ n`) modular
  adder and subtractor using **1** dirty borrowed qubit (`≤ 110 n` / `≤ 112 n` gates).

## Main definitions

* `decBorrCodes`, `incBorrCodes`, `ctrlDecCodes`, `ctrlIncCodes`.
* `mctOneBorrAny`, `ctrlInc1BorrCodes`.
* `addMToNCodes`, `subMToNCodes`.

## Main results

* `classicalRun_decBorrCodes`, `classicalRun_incBorrCodes`.
* `classicalRun_ctrlDecCodes`, `classicalRun_ctrlIncCodes`, `classicalRun_ctrlInc1BorrCodes`.
* `classicalRun_addMToNCodes`, `classicalRun_subMToNCodes`.
-/

public section

namespace Papers.arxiv_2309_09350

open Cslib.Quantum Cslib.Quantum.GateCode

/-! ### Borrowed-qubit incrementers (`decBorr`, `incBorr`, `ctrlDec`, `ctrlInc`) -/

/-- Zero-ancilla decrement `b ↦ (b - 1) mod 2^k` using `k` dirty borrowed qubits `g`. -/
def decBorrCodes (b g : List ℕ) : List GateCode :=
  notLayerCodes g ++ ttkAddCodes g b ++ notLayerCodes g ++ ttkAddCodes g b

/-- Zero-ancilla increment `b ↦ (b + 1) mod 2^k` using `k` dirty borrowed qubits `g`. -/
def incBorrCodes (b g : List ℕ) : List GateCode :=
  notLayerCodes b ++ decBorrCodes b g ++ notLayerCodes b

/-- Zero-ancilla controlled decrement `if c then b ↦ (b - 1) mod 2^k` using `k` borrowed `g`. -/
def ctrlDecCodes (c : ℕ) (b g : List ℕ) : List GateCode :=
  ctrlNotLayerCodes c g ++ ttkAddCodes g b ++ ctrlNotLayerCodes c b ++
    ctrlNotLayerCodes c g ++ ttkSubCodes g b ++ ctrlNotLayerCodes c b

/-- Zero-ancilla controlled increment `if c then b ↦ (b + 1) mod 2^k` using `k` borrowed `g`. -/
def ctrlIncCodes (c : ℕ) (b g : List ℕ) : List GateCode :=
  notLayerCodes b ++ ctrlDecCodes c b g ++ notLayerCodes b

theorem decBorrCodes_length (b g : List ℕ) (hlg : g.length = b.length) :
    (decBorrCodes b g).length ≤ 16 * b.length := by
  unfold decBorrCodes
  simp only [List.length_append, notLayerCodes_length, hlg]
  have := ttkAddCodes_length g b
  omega

theorem incBorrCodes_length (b g : List ℕ) (hlg : g.length = b.length) :
    (incBorrCodes b g).length ≤ 18 * b.length := by
  unfold incBorrCodes
  simp only [List.length_append, notLayerCodes_length]
  have := decBorrCodes_length b g hlg
  omega

theorem ctrlDecCodes_length (c : ℕ) (b g : List ℕ) (hlg : g.length = b.length) :
    (ctrlDecCodes c b g).length ≤ 20 * b.length := by
  unfold ctrlDecCodes
  simp only [List.length_append, ctrlNotLayerCodes_length, hlg]
  have h1 := ttkAddCodes_length g b
  have h2 := ttkSubCodes_length g b hlg
  omega

theorem ctrlIncCodes_length (c : ℕ) (b g : List ℕ) (hlg : g.length = b.length) :
    (ctrlIncCodes c b g).length ≤ 22 * b.length := by
  unfold ctrlIncCodes
  simp only [List.length_append, notLayerCodes_length]
  have := ctrlDecCodes_length c b g hlg
  omega

theorem decBorrCodes_isClassical {N : ℕ} {b g : List ℕ} (hlg : g.length = b.length)
    (hnd : (g ++ b).Nodup) (hlt : ∀ q ∈ g ++ b, q < N) :
    IsClassical N (decBorrCodes b g) := by
  have hng := notLayerCodes_isClassical fun q hq => hlt q (List.mem_append_left _ hq)
  have hadd := ttkAddCodes_isClassical hlg hnd hlt
  simp only [decBorrCodes, IsClassical.append]
  exact ⟨⟨⟨hng, hadd⟩, hng⟩, hadd⟩

theorem incBorrCodes_isClassical {N : ℕ} {b g : List ℕ} (hlg : g.length = b.length)
    (hnd : (g ++ b).Nodup) (hlt : ∀ q ∈ g ++ b, q < N) :
    IsClassical N (incBorrCodes b g) := by
  have hnb := notLayerCodes_isClassical fun q hq => hlt q (List.mem_append_right _ hq)
  simp only [incBorrCodes, IsClassical.append]
  exact ⟨⟨hnb, decBorrCodes_isClassical hlg hnd hlt⟩, hnb⟩

theorem ctrlDecCodes_isClassical {N c : ℕ} {b g : List ℕ} (hlg : g.length = b.length)
    (hnd : (c :: (g ++ b)).Nodup) (hlt : ∀ q ∈ c :: (g ++ b), q < N) :
    IsClassical N (ctrlDecCodes c b g) := by
  have hc : c < N := hlt c (List.mem_cons_self ..)
  have hc_not : c ∉ g ++ b := (List.nodup_cons.mp hnd).1
  have hnd_gb : (g ++ b).Nodup := (List.nodup_cons.mp hnd).2
  have hlt_gb : ∀ q ∈ g ++ b, q < N := fun q hq => hlt q (List.mem_cons_of_mem _ hq)
  have hcg := ctrlNotLayerCodes_isClassical hc (fun h => hc_not (List.mem_append_left _ h))
    (fun q hq => hlt_gb q (List.mem_append_left _ hq))
  have hcb := ctrlNotLayerCodes_isClassical hc (fun h => hc_not (List.mem_append_right _ h))
    (fun q hq => hlt_gb q (List.mem_append_right _ hq))
  have hadd := ttkAddCodes_isClassical hlg hnd_gb hlt_gb
  have hsub := ttkSubCodes_isClassical hlg hnd_gb hlt_gb
  simp only [ctrlDecCodes, IsClassical.append]
  exact ⟨⟨⟨⟨⟨hcg, hadd⟩, hcb⟩, hcg⟩, hsub⟩, hcb⟩

theorem ctrlIncCodes_isClassical {N c : ℕ} {b g : List ℕ} (hlg : g.length = b.length)
    (hnd : (c :: (g ++ b)).Nodup) (hlt : ∀ q ∈ c :: (g ++ b), q < N) :
    IsClassical N (ctrlIncCodes c b g) := by
  have hnb := notLayerCodes_isClassical fun q hq =>
    hlt q (List.mem_cons_of_mem _ (List.mem_append_right _ hq))
  simp only [ctrlIncCodes, IsClassical.append]
  exact ⟨⟨hnb, ctrlDecCodes_isClassical hlg hnd hlt⟩, hnb⟩

/-- Modular complement helper: bitwise complement of decrement is increment. -/
private theorem mod_not_dec_not {M B : ℕ} (hM : 0 < M) (hB : B < M) :
    M - 1 - ((M - 1 - B + M - 1) % M) = (B + 1) % M := by
  by_cases h0 : B + 1 = M
  · have hmod : (M - 1 - B + M - 1) % M = M - 1 := by
      have : M - 1 - B + M - 1 = M - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show B + 1 = M by omega, Nat.mod_self]; omega
  · have hmod : (M - 1 - B + M - 1) % M = M - 2 - B := by
      conv_lhs => rw [show M - 1 - B + M - 1 = (M - 2 - B) + M by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega

/-- Modular complement helper: bitwise complement of increment is decrement. -/
private theorem mod_not_inc_not {M B : ℕ} (hM : 0 < M) (hB : B < M) :
    M - 1 - ((M - 1 - B + 1) % M) = (B + M - 1) % M := by
  by_cases h0 : B = 0
  · subst h0
    have h1 : M - 1 - 0 + 1 = M := by omega
    rw [h1, Nat.mod_self, show 0 + M - 1 = M - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    omega
  · have h1 : (M - 1 - B + 1) % M = M - B := by
      rw [show M - 1 - B + 1 = M - B by omega, Nat.mod_eq_of_lt (by omega)]
    have h2 : (B + M - 1) % M = B - 1 := by
      rw [show B + M - 1 = (B - 1) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]; omega

/-- Splitting modular addition across a `k`-bit low register and an `r`-bit high register. -/
private theorem add_split_mod {k r A L H : ℕ} (hA : A < 2 ^ k) (hL : L < 2 ^ k) (hH : H < 2 ^ r) :
    (A + L) % 2 ^ k + 2 ^ k * ((H + if 2 ^ k ≤ A + L then 1 else 0) % 2 ^ r) =
      (L + 2 ^ k * H + A) % 2 ^ (k + r) := by
  rw [pow_add]
  have hk : 0 < 2 ^ k := Nat.two_pow_pos k
  have hr : 0 < 2 ^ r := Nat.two_pow_pos r
  have hprod : 2 ^ k * H + 2 ^ k ≤ 2 ^ k * 2 ^ r := by
    have : H + 1 ≤ 2 ^ r := by omega
    have := Nat.mul_le_mul_left (2 ^ k) this
    linarith
  by_cases hc : 2 ^ k ≤ A + L
  · simp only [hc, ↓reduceIte]
    have hlo : (A + L) % 2 ^ k = A + L - 2 ^ k := by
      conv_lhs => rw [show A + L = (A + L - 2 ^ k) + 2 ^ k by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hlo]
    by_cases hHmax : H + 1 = 2 ^ r
    · rw [hHmax, Nat.mod_self, mul_zero, add_zero]
      have htot : L + 2 ^ k * H + A = (A + L - 2 ^ k) + 2 ^ k * 2 ^ r := by
        have : 2 ^ k * 2 ^ r = 2 ^ k * H + 2 ^ k := by rw [← hHmax]; ring
        omega
      rw [htot, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
      have htot : L + 2 ^ k * H + A = (A + L - 2 ^ k) + 2 ^ k * (H + 1) := by ring_nf; omega
      have hlt_tot : (A + L - 2 ^ k) + 2 ^ k * (H + 1) < 2 ^ k * 2 ^ r := by
        have hle2 : 2 ^ k * (H + 1) + 2 ^ k ≤ 2 ^ k * 2 ^ r := by
          have : H + 2 ≤ 2 ^ r := by omega
          have := Nat.mul_le_mul_left (2 ^ k) this
          linarith
        omega
      rw [htot, Nat.mod_eq_of_lt hlt_tot]
  · simp only [hc, ↓reduceIte, add_zero, Nat.mod_eq_of_lt hH]
    rw [Nat.mod_eq_of_lt (by omega : A + L < 2 ^ k)]
    have htot : L + 2 ^ k * H + A = (A + L) + 2 ^ k * H := by omega
    rw [htot, Nat.mod_eq_of_lt (by omega)]

theorem classicalRun_decBorrCodes {N : ℕ} {b g : List ℕ} (hlg : g.length = b.length)
    (hnd : (g ++ b).Nodup) (hlt : ∀ q ∈ g ++ b, q < N) (x : Fin N → Bool) :
    let y := classicalRun (decBorrCodes b g) x
    regVal b y = (regVal b x + 2 ^ b.length - 1) % 2 ^ b.length ∧
    (∀ q, q ∉ b → readBit y q = readBit x q) := by
  have hndg : g.Nodup := (List.nodup_append.mp hnd).1
  have hltg : ∀ q ∈ g, q < N := fun q hq => hlt q (List.mem_append_left _ hq)
  set x₁ := classicalRun (notLayerCodes g) x
  set x₂ := classicalRun (ttkAddCodes g b) x₁
  set x₃ := classicalRun (notLayerCodes g) x₂
  set y := classicalRun (ttkAddCodes g b) x₃
  have h1_out : ∀ q, q ∉ g → readBit x₁ q = readBit x q := fun q hqg => by
    by_cases hql : q < N
    · rw [readBit_of_lt _ hql, readBit_of_lt _ hql]
      dsimp only [x₁]
      rw [classicalRun_notLayerCodes hndg hltg]; simp [hqg]
    · rw [readBit_of_le _ (not_lt.mp hql), readBit_of_le _ (not_lt.mp hql)]
  have h1g : regVal g x₁ = 2 ^ b.length - 1 - regVal g x := by
    rw [← hlg]; exact regVal_notLayer hndg hltg x
  have h1b : regVal b x₁ = regVal b x := regVal_congr fun q hq =>
    h1_out q fun hg => (List.nodup_append.mp hnd).2.2 q hg q hq rfl
  obtain ⟨_, h2b, h2o⟩ := classicalRun_ttkAddCodes hlg hnd hlt x₁
  have h3_out : ∀ q, q ∉ g → readBit x₃ q = readBit x₂ q := fun q hqg => by
    by_cases hql : q < N
    · rw [readBit_of_lt _ hql, readBit_of_lt _ hql]
      dsimp only [x₃]
      rw [classicalRun_notLayerCodes hndg hltg]; simp [hqg]
    · rw [readBit_of_le _ (not_lt.mp hql), readBit_of_le _ (not_lt.mp hql)]
  have h3g_bit : ∀ q ∈ g, readBit x₃ q = readBit x q := fun q hqg => by
    have hql := hltg q hqg
    have hqb : q ∉ b := fun hb => (List.nodup_append.mp hnd).2.2 q hqg q hb rfl
    rw [readBit_of_lt _ hql]
    dsimp only [x₃]
    rw [classicalRun_notLayerCodes hndg hltg]
    simp only [hqg, ↓reduceIte]
    rw [← readBit_of_lt x₂ hql, h2o q hqb, readBit_of_lt x₁ hql]
    dsimp only [x₁]
    rw [classicalRun_notLayerCodes hndg hltg]
    simp [hqg, readBit_of_lt _ hql]
  have h3g : regVal g x₃ = regVal g x := regVal_congr h3g_bit
  have h3b : regVal b x₃ = regVal b x₂ := regVal_congr fun q hq =>
    h3_out q fun hg => (List.nodup_append.mp hnd).2.2 q hg q hq rfl
  obtain ⟨_, h4b, h4o⟩ := classicalRun_ttkAddCodes hlg hnd hlt x₃
  have hy_eq : classicalRun (decBorrCodes b g) x = y := by
    simp [decBorrCodes, classicalRun_append, y, x₃, x₂, x₁]
  rw [hy_eq]
  refine ⟨?_, fun q hqb => ?_⟩
  · rw [h4b, h3g, h3b, h2b, h1g, h1b, hlg]
    set M := 2 ^ b.length
    have hG : regVal g x < M := by dsimp [M]; rw [← hlg]; exact regVal_lt g x
    have hB : regVal b x < M := regVal_lt b x
    have hM : 0 < M := Nat.two_pow_pos _
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show regVal g x + (M - 1 - regVal g x + regVal b x) = (regVal b x + M - 1) by omega]
  · rw [h4o q hqb]
    by_cases hqg : q ∈ g
    · exact h3g_bit q hqg
    · rw [h3_out q hqg, h2o q hqb, h1_out q hqg]

theorem classicalRun_incBorrCodes {N : ℕ} {b g : List ℕ} (hlg : g.length = b.length)
    (hnd : (g ++ b).Nodup) (hlt : ∀ q ∈ g ++ b, q < N) (x : Fin N → Bool) :
    let y := classicalRun (incBorrCodes b g) x
    regVal b y = (regVal b x + 1) % 2 ^ b.length ∧
    (∀ q, q ∉ b → readBit y q = readBit x q) := by
  have hndb : b.Nodup := (List.nodup_append.mp hnd).2.1
  have hltb : ∀ q ∈ b, q < N := fun q hq => hlt q (List.mem_append_right _ hq)
  set x₁ := classicalRun (notLayerCodes b) x
  set x₂ := classicalRun (decBorrCodes b g) x₁
  set y := classicalRun (notLayerCodes b) x₂
  have h1_out : ∀ q, q ∉ b → readBit x₁ q = readBit x q := fun q hqb => by
    by_cases hql : q < N
    · rw [readBit_of_lt _ hql, readBit_of_lt _ hql]
      dsimp only [x₁]
      rw [classicalRun_notLayerCodes hndb hltb]; simp [hqb]
    · rw [readBit_of_le _ (not_lt.mp hql), readBit_of_le _ (not_lt.mp hql)]
  obtain ⟨h2b, h2o⟩ := classicalRun_decBorrCodes hlg hnd hlt x₁
  have h3_out : ∀ q, q ∉ b → readBit y q = readBit x₂ q := fun q hqb => by
    by_cases hql : q < N
    · rw [readBit_of_lt _ hql, readBit_of_lt _ hql]
      dsimp only [y]
      rw [classicalRun_notLayerCodes hndb hltb]; simp [hqb]
    · rw [readBit_of_le _ (not_lt.mp hql), readBit_of_le _ (not_lt.mp hql)]
  have hy_eq : classicalRun (incBorrCodes b g) x = y := by
    simp [incBorrCodes, classicalRun_append, y, x₂, x₁]
  rw [hy_eq]
  refine ⟨?_, fun q hqb => by rw [h3_out q hqb, h2o q hqb, h1_out q hqb]⟩
  rw [regVal_notLayer hndb hltb x₂, h2b, regVal_notLayer hndb hltb x]
  exact mod_not_dec_not (Nat.two_pow_pos _) (regVal_lt b x)

theorem classicalRun_ctrlDecCodes {N c : ℕ} {b g : List ℕ} (hlg : g.length = b.length)
    (hnd : (c :: (g ++ b)).Nodup) (hlt : ∀ q ∈ c :: (g ++ b), q < N) (x : Fin N → Bool) :
    let y := classicalRun (ctrlDecCodes c b g) x
    regVal b y = (if readBit x c then (regVal b x + 2 ^ b.length - 1) % 2 ^ b.length
      else regVal b x) ∧
    (∀ q, q ∉ b → readBit y q = readBit x q) := by
  have hc_not : c ∉ g ++ b := (List.nodup_cons.mp hnd).1
  have hc_not_g : c ∉ g := fun h => hc_not (List.mem_append_left _ h)
  have hc_not_b : c ∉ b := fun h => hc_not (List.mem_append_right _ h)
  have hnd_gb : (g ++ b).Nodup := (List.nodup_cons.mp hnd).2
  have hndg : g.Nodup := (List.nodup_append.mp hnd_gb).1
  have hndb : b.Nodup := (List.nodup_append.mp hnd_gb).2.1
  have hlt_gb : ∀ q ∈ g ++ b, q < N := fun q hq => hlt q (List.mem_cons_of_mem _ hq)
  have hltg : ∀ q ∈ g, q < N := fun q hq => hlt_gb q (List.mem_append_left _ hq)
  have hltb : ∀ q ∈ b, q < N := fun q hq => hlt_gb q (List.mem_append_right _ hq)
  have hdisj : ∀ q, q ∈ g → q ∉ b := fun q hqg hqb =>
    (List.nodup_append.mp hnd_gb).2.2 q hqg q hqb rfl
  have hdisj' : ∀ q, q ∈ b → q ∉ g := fun q hqb hqg => hdisj q hqg hqb
  set x₁ := classicalRun (ctrlNotLayerCodes c g) x
  set x₂ := classicalRun (ttkAddCodes g b) x₁
  set x₃ := classicalRun (ctrlNotLayerCodes c b) x₂
  set x₄ := classicalRun (ctrlNotLayerCodes c g) x₃
  set x₅ := classicalRun (ttkSubCodes g b) x₄
  set y := classicalRun (ctrlNotLayerCodes c b) x₅
  have hcn_out : ∀ (l : List ℕ) (hnl : c ∉ l) (hndl : l.Nodup) (hltl : ∀ q ∈ l, q < N)
      (z : Fin N → Bool) (q : ℕ), q ∉ l →
      readBit (classicalRun (ctrlNotLayerCodes c l) z) q = readBit z q := by
    intro l hnl hndl hltl z q hql
    by_cases hqN : q < N
    · rw [readBit_of_lt _ hqN, readBit_of_lt _ hqN,
        classicalRun_ctrlNotLayerCodes hnl hndl hltl]; simp [hql]
    · rw [readBit_of_le _ (not_lt.mp hqN), readBit_of_le _ (not_lt.mp hqN)]
  have h1o := hcn_out g hc_not_g hndg hltg x
  have h1c : readBit x₁ c = readBit x c := h1o c hc_not_g
  obtain ⟨_, h2b, h2o⟩ := classicalRun_ttkAddCodes hlg hnd_gb hlt_gb x₁
  have h2c : readBit x₂ c = readBit x c := (h2o c hc_not_b).trans h1c
  have h3o := hcn_out b hc_not_b hndb hltb x₂
  have h3c : readBit x₃ c = readBit x c := (h3o c hc_not_b).trans h2c
  have h4o := hcn_out g hc_not_g hndg hltg x₃
  have h4c : readBit x₄ c = readBit x c := (h4o c hc_not_g).trans h3c
  have h4g_bit : ∀ q ∈ g, readBit x₄ q = readBit x q := fun q hqg => by
    have hqN := hltg q hqg
    rw [readBit_of_lt _ hqN]
    dsimp only [x₄]
    rw [classicalRun_ctrlNotLayerCodes hc_not_g hndg hltg]
    simp only [hqg, ↓reduceIte, h3c]
    rw [← readBit_of_lt x₃ hqN, h3o q (hdisj q hqg), h2o q (hdisj q hqg), readBit_of_lt x₁ hqN]
    dsimp only [x₁]
    rw [classicalRun_ctrlNotLayerCodes hc_not_g hndg hltg]
    simp [hqg, readBit_of_lt _ hqN]
  obtain ⟨_, h5b, h5o⟩ := classicalRun_ttkSubCodes hlg hnd_gb hlt_gb x₄
  have h5c : readBit x₅ c = readBit x c := (h5o c hc_not_b).trans h4c
  have h6o := hcn_out b hc_not_b hndb hltb x₅
  have hy_eq : classicalRun (ctrlDecCodes c b g) x = y := by
    simp [ctrlDecCodes, classicalRun_append, y, x₅, x₄, x₃, x₂, x₁]
  rw [hy_eq]
  have hyo : ∀ q, q ∉ b → readBit y q = readBit x q := fun q hqb => by
    rw [h6o q hqb, h5o q hqb]
    by_cases hqg : q ∈ g
    · exact h4g_bit q hqg
    · rw [h4o q hqg, h3o q hqb, h2o q hqb, h1o q hqg]
  refine ⟨?_, hyo⟩
  have h1g := regVal_ctrlNotLayer hc_not_g hndg hltg x
  have h1b : regVal b x₁ = regVal b x := regVal_congr fun q hq => h1o q (hdisj' q hq)
  have h3b := regVal_ctrlNotLayer hc_not_b hndb hltb x₂
  have h4b : regVal b x₄ = regVal b x₃ := regVal_congr fun q hq => h4o q (hdisj' q hq)
  have h4g : regVal g x₄ = regVal g x := regVal_congr h4g_bit
  have h6b := regVal_ctrlNotLayer hc_not_b hndb hltb x₅
  rw [h6b, h5c, h5b, h4g, h4b, h3b, h2c, h2b, h1g, h1b, hlg]
  set M := 2 ^ b.length
  have hM : 0 < M := Nat.two_pow_pos _
  have hG : regVal g x < M := by dsimp [M]; rw [← hlg]; exact regVal_lt g x
  have hB : regVal b x < M := regVal_lt b x
  cases readBit x c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt2 : (regVal g x + regVal b x) % M < M := Nat.mod_lt _ hM
    rw [show (regVal g x + regVal b x) % M + M - regVal g x =
        (regVal g x + regVal b x) % M + (M - regVal g x) by omega,
      Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show regVal g x + regVal b x + (M - regVal g x) = regVal b x + M by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hB]
  · simp only [↓reduceIte]
    set S := (M - 1 - regVal g x + regVal b x) % M
    have hS : S < M := Nat.mod_lt _ hM
    have hStep : (M - 1 - S + M - regVal g x) % M = (M - regVal b x) % M := by
      have hadd : (M - 1 - S + M - regVal g x + (M - 1 - regVal g x + regVal b x)) % M =
          (M - regVal b x + (M - 1 - regVal g x + regVal b x)) % M := by
        rw [show M - 1 - S + M - regVal g x + (M - 1 - regVal g x + regVal b x) =
            ((M - 1 - S) + (M - 1 - regVal g x + regVal b x)) + (M - regVal g x) by omega,
          Nat.add_mod ((M - 1 - S) + _) _, Nat.add_mod (M - 1 - S) _,
          show (M - 1 - regVal g x + regVal b x) % M = S from rfl,
          Nat.mod_eq_of_lt (by omega : M - 1 - S < M),
          show M - 1 - S + S = M - 1 by omega, Nat.mod_eq_of_lt (by omega : M - 1 < M),
          Nat.add_mod_mod,
          show M - 1 + (M - regVal g x) = (M - 1 - regVal g x) + M by omega,
          Nat.add_mod_right,
          show M - regVal b x + (M - 1 - regVal g x + regVal b x) =
            (M - 1 - regVal g x) + M by omega,
          Nat.add_mod_right]
      have hcan : ∀ u v w : ℕ, (u + w) % M = (v + w) % M → u % M = v % M := by
        intro u v w heq
        have hw : w % M < M := Nat.mod_lt w hM
        have hw0 : (w + (M - w % M)) % M = 0 := by
          rw [Nat.add_mod, Nat.add_mod_mod, show w % M + (M - w % M) = M by omega, Nat.mod_self]
        have h1 : (u + w + (M - w % M)) % M = u % M := by
          rw [Nat.add_assoc, Nat.add_mod u _, hw0, add_zero, Nat.mod_mod]
        have h2 : (v + w + (M - w % M)) % M = v % M := by
          rw [Nat.add_assoc, Nat.add_mod v _, hw0, add_zero, Nat.mod_mod]
        rw [← h1, ← h2, Nat.add_mod (u + w) _, heq, ← Nat.add_mod]
      exact hcan _ _ _ hadd
    rw [hStep]
    by_cases hB0 : regVal b x = 0
    · simp [hB0, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
    · rw [Nat.mod_eq_of_lt (by omega : M - regVal b x < M),
        show regVal b x + M - 1 = (regVal b x - 1) + M by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : regVal b x - 1 < M)]
      omega

theorem classicalRun_ctrlIncCodes {N c : ℕ} {b g : List ℕ} (hlg : g.length = b.length)
    (hnd : (c :: (g ++ b)).Nodup) (hlt : ∀ q ∈ c :: (g ++ b), q < N) (x : Fin N → Bool) :
    let y := classicalRun (ctrlIncCodes c b g) x
    regVal b y = (if readBit x c then (regVal b x + 1) % 2 ^ b.length else regVal b x) ∧
    (∀ q, q ∉ b → readBit y q = readBit x q) := by
  have hc_not_b : c ∉ b := fun h => (List.nodup_cons.mp hnd).1 (List.mem_append_right _ h)
  have hndb : b.Nodup := (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.1
  have hltb : ∀ q ∈ b, q < N := fun q hq =>
    hlt q (List.mem_cons_of_mem _ (List.mem_append_right _ hq))
  set x₁ := classicalRun (notLayerCodes b) x
  set x₂ := classicalRun (ctrlDecCodes c b g) x₁
  set y := classicalRun (notLayerCodes b) x₂
  have h1_out : ∀ q, q ∉ b → readBit x₁ q = readBit x q := fun q hqb => by
    by_cases hql : q < N
    · rw [readBit_of_lt _ hql, readBit_of_lt _ hql]
      dsimp only [x₁]
      rw [classicalRun_notLayerCodes hndb hltb]; simp [hqb]
    · rw [readBit_of_le _ (not_lt.mp hql), readBit_of_le _ (not_lt.mp hql)]
  obtain ⟨h2b, h2o⟩ := classicalRun_ctrlDecCodes hlg hnd hlt x₁
  have h3_out : ∀ q, q ∉ b → readBit y q = readBit x₂ q := fun q hqb => by
    by_cases hql : q < N
    · rw [readBit_of_lt _ hql, readBit_of_lt _ hql]
      dsimp only [y]
      rw [classicalRun_notLayerCodes hndb hltb]; simp [hqb]
    · rw [readBit_of_le _ (not_lt.mp hql), readBit_of_le _ (not_lt.mp hql)]
  have hy_eq : classicalRun (ctrlIncCodes c b g) x = y := by
    simp [ctrlIncCodes, classicalRun_append, y, x₂, x₁]
  rw [hy_eq]
  refine ⟨?_, fun q hqb => by rw [h3_out q hqb, h2o q hqb, h1_out q hqb]⟩
  rw [regVal_notLayer hndb hltb x₂, h2b, h1_out c hc_not_b, regVal_notLayer hndb hltb x]
  cases readBit x c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hltB := regVal_lt b x
    omega
  · simp only [↓reduceIte]
    exact mod_not_dec_not (Nat.two_pow_pos _) (regVal_lt b x)

/-! ### 1-borrowed controlled incrementer `ctrlInc1BorrCodes` & `addMToNCodes` -/

/-- General `mctOneBorrAny cs b tgt` handling any `|cs| ≥ 0` controls with 1 borrowed bit `b`. -/
def mctOneBorrAny (cs : List ℕ) (b tgt : ℕ) : List GateCode :=
  match cs with
  | [] => [(false, tgt, [])]
  | [c₀] => [(false, tgt, [c₀])]
  | [c₀, c₁] => [(false, tgt, [c₀, c₁])]
  | _ => mctOneBorrCodes cs b tgt

theorem mctOneBorrAny_length (cs : List ℕ) (b tgt : ℕ) :
    (mctOneBorrAny cs b tgt).length ≤ 8 * cs.length + 1 := by
  rcases cs with _ | ⟨c₀, _ | ⟨c₁, _ | ⟨c₂, cs'⟩⟩⟩
  · simp [mctOneBorrAny]
  · simp [mctOneBorrAny]
  · simp [mctOneBorrAny]
  · have h := mctOneBorrCodes_length (ctrls := c₀ :: c₁ :: c₂ :: cs') (b := b) (tgt := tgt)
      (by simp)
    simp only [mctOneBorrAny]
    omega

theorem mctOneBorrAny_isClassical {N : ℕ} {cs : List ℕ} {b tgt : ℕ}
    (hnd : (tgt :: b :: cs).Nodup) (hlt : ∀ q ∈ tgt :: b :: cs, q < N) :
    IsClassical N (mctOneBorrAny cs b tgt) := by
  rcases cs with _ | ⟨c₀, _ | ⟨c₁, _ | ⟨c₂, cs'⟩⟩⟩
  · intro g hg; simp only [mctOneBorrAny, List.mem_singleton] at hg; subst hg
    exact ⟨rfl, by simp, by simp, fun q hq => by
      simp only [List.mem_singleton] at hq; rw [hq]; exact hlt tgt (by simp)⟩
  · intro g hg; simp only [mctOneBorrAny, List.mem_singleton] at hg; subst hg
    have hne : tgt ≠ c₀ := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
    refine ⟨rfl, by simp, by simp [hne], fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact hlt _ (by simp)
  · intro g hg; simp only [mctOneBorrAny, List.mem_singleton] at hg; subst hg
    have hsub : List.Sublist [tgt, c₀, c₁] (tgt :: b :: [c₀, c₁]) :=
      List.Sublist.cons_cons tgt (List.sublist_cons_self b _)
    refine ⟨rfl, by simp, hnd.sublist hsub, fun q hq => hlt q (hsub.subset hq)⟩
  · exact mctOneBorrCodes_isClassical hnd hlt

theorem classicalRun_mctOneBorrAny {N : ℕ} {cs : List ℕ} {b tgt : ℕ}
    (hnd : (tgt :: b :: cs).Nodup) (hlt : ∀ q ∈ tgt :: b :: cs, q < N) (x : Fin N → Bool) :
    classicalRun (mctOneBorrAny cs b tgt) x =
      Function.update x ⟨tgt, hlt tgt (List.mem_cons_self ..)⟩
        (x ⟨tgt, hlt tgt (List.mem_cons_self ..)⟩ ^^ cs.all (readBit x)) := by
  have ht : tgt < N := hlt tgt (List.mem_cons_self ..)
  rcases cs with _ | ⟨c₀, _ | ⟨c₁, _ | ⟨c₂, cs'⟩⟩⟩
  · simp [mctOneBorrAny, classicalStep, ht]
  · simp [mctOneBorrAny, classicalStep, ht]
  · simp [mctOneBorrAny, classicalStep, ht]
  · exact classicalRun_mctOneBorrCodes (by simp) hnd hlt x

/-- **5-step dirty-trigger increment lemma**: given any classical trigger circuit `trig` that flips
a dirty wire `b_ext` by `t : Bool` (without touching `hi` or any wire outside `b_ext`), and any
controlled incrementer `incHi` / decrementer `decHi` on `hi` controlled by `b_ext` (leaving all
wires outside `hi` unchanged), the 6-piece sequence
`ctrlNot(b_ext, hi) ++ decHi ++ trig ++ incHi ++ trig ++ ctrlNot(b_ext, hi)`
computes `regVal hi ↦ (regVal hi + if t then 1 else 0) mod 2^|hi|` and restores `b_ext` and every
other wire. -/
private theorem classicalRun_dirtyTrigger_inc {N b_ext : ℕ} {hi : List ℕ}
    {trig decHi incHi : List GateCode} (hb_lt : b_ext < N) (hb_not : b_ext ∉ hi)
    (hnd_hi : hi.Nodup) (hlt_hi : ∀ q ∈ hi, q < N)
    (x : Fin N → Bool) (t : Bool)
    (hdec : ∀ z : Fin N → Bool,
      regVal hi (classicalRun decHi z) =
        (if readBit z b_ext then (regVal hi z + 2 ^ hi.length - 1) % 2 ^ hi.length
         else regVal hi z) ∧
      (∀ q, q ∉ hi → readBit (classicalRun decHi z) q = readBit z q))
    (hinc : ∀ z : Fin N → Bool,
      regVal hi (classicalRun incHi z) =
        (if readBit z b_ext then (regVal hi z + 1) % 2 ^ hi.length else regVal hi z) ∧
      (∀ q, q ∉ hi → readBit (classicalRun incHi z) q = readBit z q))
    (htrig : ∀ z : Fin N → Bool, (∀ q, q ∉ hi → q ≠ b_ext → readBit z q = readBit x q) →
      classicalRun trig z =
        Function.update z ⟨b_ext, hb_lt⟩ (z ⟨b_ext, hb_lt⟩ ^^ t)) :
    let full := ctrlNotLayerCodes b_ext hi ++ decHi ++ trig ++ incHi ++ trig ++
      ctrlNotLayerCodes b_ext hi
    let y := classicalRun full x
    regVal hi y = (regVal hi x + if t then 1 else 0) % 2 ^ hi.length ∧
    (∀ q, q ∉ hi → readBit y q = readBit x q) := by
  intro full y
  have hcn_out : ∀ (z : Fin N → Bool) (q : ℕ), q ∉ hi →
      readBit (classicalRun (ctrlNotLayerCodes b_ext hi) z) q = readBit z q := fun z q hq => by
    by_cases hqN : q < N
    · rw [readBit_of_lt _ hqN, readBit_of_lt _ hqN,
        classicalRun_ctrlNotLayerCodes hb_not hnd_hi hlt_hi]; simp [hq]
    · rw [readBit_of_le _ (not_lt.mp hqN), readBit_of_le _ (not_lt.mp hqN)]
  set x₁ := classicalRun (ctrlNotLayerCodes b_ext hi) x
  set x₂ := classicalRun decHi x₁
  set x₃ := classicalRun trig x₂
  set x₄ := classicalRun incHi x₃
  set x₅ := classicalRun trig x₄
  set x₆ := classicalRun (ctrlNotLayerCodes b_ext hi) x₅
  have h1o := hcn_out x
  obtain ⟨h2hi, h2o⟩ := hdec x₁
  have hx₂_ext : ∀ q, q ∉ hi → q ≠ b_ext → readBit x₂ q = readBit x q := fun q hq _ =>
    (h2o q hq).trans (h1o q hq)
  have hx₂_b : readBit x₂ b_ext = readBit x b_ext := (h2o b_ext hb_not).trans (h1o b_ext hb_not)
  have hx₃_eq : x₃ = Function.update x₂ ⟨b_ext, hb_lt⟩ (x₂ ⟨b_ext, hb_lt⟩ ^^ t) :=
    htrig x₂ hx₂_ext
  have hx₃_b : readBit x₃ b_ext = (readBit x b_ext ^^ t) := by
    rw [hx₃_eq, readBit_of_lt _ hb_lt, Function.update_self, ← readBit_of_lt x₂ hb_lt, hx₂_b]
  have hx₃_hi : regVal hi x₃ = regVal hi x₂ := regVal_congr fun q hq => by
    have hqN := hlt_hi q hq
    have hne : q ≠ b_ext := fun h => hb_not (h ▸ hq)
    rw [hx₃_eq, readBit_of_lt _ hqN, readBit_of_lt _ hqN,
      Function.update_of_ne (fun h => hne (congrArg Fin.val h))]
  have hx₃_ext : ∀ q, q ∉ hi → q ≠ b_ext → readBit x₃ q = readBit x q := fun q hq hne => by
    by_cases hqN : q < N
    · rw [hx₃_eq, readBit_of_lt _ hqN,
        Function.update_of_ne (fun h => hne (congrArg Fin.val h)), ← readBit_of_lt x₂ hqN,
        hx₂_ext q hq hne]
    · rw [readBit_of_le _ (not_lt.mp hqN), readBit_of_le _ (not_lt.mp hqN)]
  obtain ⟨h4hi, h4o⟩ := hinc x₃
  have hx₄_ext : ∀ q, q ∉ hi → q ≠ b_ext → readBit x₄ q = readBit x q := fun q hq hne =>
    (h4o q hq).trans (hx₃_ext q hq hne)
  have hx₄_b : readBit x₄ b_ext = (readBit x b_ext ^^ t) := (h4o b_ext hb_not).trans hx₃_b
  have hx₅_eq : x₅ = Function.update x₄ ⟨b_ext, hb_lt⟩ (x₄ ⟨b_ext, hb_lt⟩ ^^ t) :=
    htrig x₄ hx₄_ext
  have hx₅_b : readBit x₅ b_ext = readBit x b_ext := by
    rw [hx₅_eq, readBit_of_lt _ hb_lt, Function.update_self, ← readBit_of_lt x₄ hb_lt, hx₄_b,
      Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have hx₅_hi : regVal hi x₅ = regVal hi x₄ := regVal_congr fun q hq => by
    have hqN := hlt_hi q hq
    have hne : q ≠ b_ext := fun h => hb_not (h ▸ hq)
    rw [hx₅_eq, readBit_of_lt _ hqN, readBit_of_lt _ hqN,
      Function.update_of_ne (fun h => hne (congrArg Fin.val h))]
  have hx₅_ext : ∀ q, q ∉ hi → q ≠ b_ext → readBit x₅ q = readBit x q := fun q hq hne => by
    by_cases hqN : q < N
    · rw [hx₅_eq, readBit_of_lt _ hqN,
        Function.update_of_ne (fun h => hne (congrArg Fin.val h)), ← readBit_of_lt x₄ hqN,
        hx₄_ext q hq hne]
    · rw [readBit_of_le _ (not_lt.mp hqN), readBit_of_le _ (not_lt.mp hqN)]
  have hy_eq : y = x₆ := by simp [y, full, classicalRun_append, x₆, x₅, x₄, x₃, x₂, x₁]
  rw [hy_eq]
  refine ⟨?_, fun q hq => ?_⟩
  · rw [regVal_ctrlNotLayer hb_not hnd_hi hlt_hi x₅, hx₅_b, hx₅_hi, h4hi, hx₃_b, hx₃_hi,
      h2hi, h1o b_ext hb_not, regVal_ctrlNotLayer hb_not hnd_hi hlt_hi x]
    set M := 2 ^ hi.length
    have hH : regVal hi x < M := regVal_lt hi x
    have hM : 0 < M := Nat.two_pow_pos _
    cases readBit x b_ext <;> cases t
    · simp [Nat.mod_eq_of_lt hH]
    · simp
    · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte, add_zero, Nat.mod_eq_of_lt hH]
      have h1 : (M - 1 - regVal hi x + M - 1) % M =
          if regVal hi x + 1 = M then M - 1 else M - 2 - regVal hi x := by
        split_ifs with hmax
        · have : M - 1 - regVal hi x + M - 1 = M - 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        · conv_lhs => rw [show M - 1 - regVal hi x + M - 1 = (M - 2 - regVal hi x) + M by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      split_ifs with hmax
      · rw [show M - 1 + 1 = M by omega, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega : M - 2 - regVal hi x + 1 < M)]; omega
    · simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact mod_not_dec_not hM hH
  · rw [hcn_out x₅ q hq]
    by_cases hqb : q = b_ext
    · subst hqb; exact hx₅_b
    · exact hx₅_ext q hq hqb

/-- **Zero-ancilla controlled incrementer using 1 dirty borrowed qubit**:
`if c then reg ↦ (reg + 1) mod 2^r` using `O(r)` `{NOT, CNOT, Toffoli}` gates (`≤ 50 * r`). -/
def ctrlInc1BorrCodes (c : ℕ) (reg : List ℕ) (b_ext : ℕ) : List GateCode :=
  match reg with
  | [] => []
  | [r₀] => [(false, r₀, [c])]
  | [r₀, r₁] => [(false, r₁, [c, r₀]), (false, r₀, [c])]
  | _ =>
    let k := reg.length / 2
    let lo := reg.take k
    let hi := reg.drop k
    let trig := mctOneBorrAny (c :: lo) (hi.getD 0 0) b_ext
    let borr_hi := (c :: lo).take hi.length
    let inc_hi := ctrlNotLayerCodes b_ext hi ++ ctrlDecCodes b_ext hi borr_hi ++
      trig ++ ctrlIncCodes b_ext hi borr_hi ++ trig ++ ctrlNotLayerCodes b_ext hi
    let inc_lo := ctrlIncCodes c lo (hi.take lo.length)
    inc_hi ++ inc_lo

private theorem getD_mem_list {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

/-- Half-split length invariants for `ctrlInc1BorrCodes` when `reg.length ≥ 3`. -/
private theorem ctrlInc1Borr_split_lengths (c : ℕ) {reg : List ℕ} (hr3 : 3 ≤ reg.length) :
    (reg.take (reg.length / 2)).length = reg.length / 2 ∧
      (reg.drop (reg.length / 2)).length = reg.length - reg.length / 2 ∧
      ((c :: reg.take (reg.length / 2)).take (reg.drop (reg.length / 2)).length).length =
        (reg.drop (reg.length / 2)).length ∧
      ((reg.drop (reg.length / 2)).take (reg.take (reg.length / 2)).length).length =
        (reg.take (reg.length / 2)).length := by
  have hlo : (reg.take (reg.length / 2)).length = reg.length / 2 :=
    List.length_take_of_le (by omega)
  have hhi : (reg.drop (reg.length / 2)).length = reg.length - reg.length / 2 := List.length_drop
  exact ⟨hlo, hhi,
    List.length_take_of_le (by simp [hlo, hhi]; omega),
    List.length_take_of_le (by simp [hlo, hhi]; omega)⟩

theorem ctrlInc1BorrCodes_length (c : ℕ) (reg : List ℕ) (b_ext : ℕ) :
    (ctrlInc1BorrCodes c reg b_ext).length ≤ 50 * reg.length := by
  rcases reg with _ | ⟨r₀, _ | ⟨r₁, _ | ⟨r₂, rs⟩⟩⟩
  · simp [ctrlInc1BorrCodes]
  · simp [ctrlInc1BorrCodes]
  · simp [ctrlInc1BorrCodes]
  · set reg := r₀ :: r₁ :: r₂ :: rs
    have hr3 : 3 ≤ reg.length := by simp [reg]
    set k := reg.length / 2
    set lo := reg.take k
    set hi := reg.drop k
    obtain ⟨hlo, hhi, hbh, hbl⟩ := ctrlInc1Borr_split_lengths c hr3
    change lo.length = k at hlo
    change hi.length = reg.length - k at hhi
    change ((c :: lo).take hi.length).length = hi.length at hbh
    change (hi.take lo.length).length = lo.length at hbl
    have hdef : ctrlInc1BorrCodes c reg b_ext =
        ctrlNotLayerCodes b_ext hi ++ ctrlDecCodes b_ext hi ((c :: lo).take hi.length) ++
        mctOneBorrAny (c :: lo) (hi.getD 0 0) b_ext ++
        ctrlIncCodes b_ext hi ((c :: lo).take hi.length) ++
        mctOneBorrAny (c :: lo) (hi.getD 0 0) b_ext ++
        ctrlNotLayerCodes b_ext hi ++ ctrlIncCodes c lo (hi.take lo.length) := rfl
    rw [hdef]
    simp only [List.length_append, ctrlNotLayerCodes_length]
    have htrig := mctOneBorrAny_length (c :: lo) (hi.getD 0 0) b_ext
    have hdec := ctrlDecCodes_length b_ext hi ((c :: lo).take hi.length) hbh
    have hinc := ctrlIncCodes_length b_ext hi ((c :: lo).take hi.length) hbh
    have hlo_c := ctrlIncCodes_length c lo (hi.take lo.length) hbl
    simp only [List.length_cons, hlo, hhi] at htrig hdec hinc hlo_c ⊢
    omega

/-- Helper packaging the `Nodup` and `< N` obligations for splitting `reg = lo ++ hi`. -/
private theorem split_nodup_facts {c b_ext : ℕ} {reg : List ℕ}
    (hnd : (c :: b_ext :: reg).Nodup) (k : ℕ) :
    let lo := reg.take k
    let hi := reg.drop k
    c ≠ b_ext ∧ c ∉ lo ∧ c ∉ hi ∧ b_ext ∉ lo ∧ b_ext ∉ hi ∧
      lo.Nodup ∧ hi.Nodup ∧ (∀ x ∈ lo, ∀ y ∈ hi, x ≠ y) := by
  intro lo hi
  have hreg_eq : lo ++ hi = reg := List.take_append_drop k reg
  rw [← hreg_eq, List.nodup_cons, List.nodup_cons, List.nodup_append] at hnd
  rcases hnd with ⟨hc_not, hb_not, hnd_lo, hnd_hi, hdisj⟩
  simp only [List.mem_cons, List.mem_append, not_or] at hc_not hb_not
  exact ⟨hc_not.1, hc_not.2.1, hc_not.2.2, hb_not.1, hb_not.2, hnd_lo, hnd_hi, hdisj⟩

/-- Packaged well-formedness obligations for the `reg.length ≥ 3` branch of `ctrlInc1BorrCodes`. -/
private theorem ctrlInc1Borr_split_wf {N c b_ext : ℕ} {reg : List ℕ} (hr3 : 3 ≤ reg.length)
    (hnd : (c :: b_ext :: reg).Nodup) (hlt : ∀ q ∈ c :: b_ext :: reg, q < N) :
    let k := reg.length / 2
    let lo := reg.take k
    let hi := reg.drop k
    lo.length = k ∧ hi.length = reg.length - k ∧
      ((c :: lo).take hi.length).length = hi.length ∧
      (hi.take lo.length).length = lo.length ∧
      b_ext ∉ hi ∧ lo.Nodup ∧ hi.Nodup ∧ (∀ x ∈ lo, ∀ y ∈ hi, x ≠ y) ∧
      c < N ∧ b_ext < N ∧ (∀ q ∈ lo, q < N) ∧ (∀ q ∈ hi, q < N) ∧
      (b_ext :: hi.getD 0 0 :: c :: lo).Nodup ∧
      (∀ q ∈ b_ext :: hi.getD 0 0 :: c :: lo, q < N) ∧
      (b_ext :: ((c :: lo).take hi.length ++ hi)).Nodup ∧
      (∀ q ∈ b_ext :: ((c :: lo).take hi.length ++ hi), q < N) ∧
      (c :: (hi.take lo.length ++ lo)).Nodup ∧
      (∀ q ∈ c :: (hi.take lo.length ++ lo), q < N) := by
  intro k lo hi
  obtain ⟨hlo, hhi, hbh, hbl⟩ := ctrlInc1Borr_split_lengths c hr3
  change lo.length = k at hlo
  change hi.length = reg.length - k at hhi
  change ((c :: lo).take hi.length).length = hi.length at hbh
  change (hi.take lo.length).length = lo.length at hbl
  have hhi0_mem : hi.getD 0 0 ∈ hi := getD_mem_list (by dsimp only [k] at hhi; omega)
  obtain ⟨hc_ne_b, hc_nlo, hc_nhi, hb_nlo, hb_nhi, hnd_lo, hnd_hi, hdisj⟩ :=
    split_nodup_facts hnd k
  have hlo_sub : ∀ q ∈ lo, q ∈ reg := fun q hq => List.mem_of_mem_take hq
  have hhi_sub : ∀ q ∈ hi, q ∈ reg := fun q hq => List.mem_of_mem_drop hq
  have hlt_c : c < N := hlt c (by simp)
  have hlt_b : b_ext < N := hlt b_ext (by simp)
  have hlt_lo : ∀ q ∈ lo, q < N := fun q hq => hlt q (by simp [hlo_sub q hq])
  have hlt_hi : ∀ q ∈ hi, q < N := fun q hq => hlt q (by simp [hhi_sub q hq])
  have hnd_trig : (b_ext :: hi.getD 0 0 :: c :: lo).Nodup := by
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, hc_nlo, hnd_lo⟩
    · simp only [List.mem_cons, not_or]
      exact ⟨fun h => hb_nhi (h ▸ hhi0_mem), Ne.symm hc_ne_b, hb_nlo⟩
    · simp only [List.mem_cons, not_or]
      exact ⟨fun h => hc_nhi (h ▸ hhi0_mem), fun h => hdisj _ h _ hhi0_mem rfl⟩
  have hlt_trig : ∀ q ∈ b_ext :: hi.getD 0 0 :: c :: lo, q < N := by
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | rfl | hq
    · exact hlt_b
    · exact hlt_hi _ hhi0_mem
    · exact hlt_c
    · exact hlt_lo q hq
  have hnd_hi_step : (b_ext :: ((c :: lo).take hi.length ++ hi)).Nodup := by
    rw [List.nodup_cons, List.nodup_append]
    have hsub := List.take_sublist hi.length (c :: lo)
    refine ⟨?_, (List.nodup_cons.mpr ⟨hc_nlo, hnd_lo⟩).sublist hsub, hnd_hi, ?_⟩
    · simp only [List.mem_append, not_or]
      refine ⟨fun h => ?_, hb_nhi⟩
      rcases List.mem_cons.mp (hsub.subset h) with rfl | h'
      · exact hc_ne_b rfl
      · exact hb_nlo h'
    · intro x hx y hy hxy
      rcases List.mem_cons.mp (hsub.subset hx) with rfl | hx'
      · exact hc_nhi (hxy ▸ hy)
      · exact hdisj x hx' y hy hxy
  have hlt_hi_step : ∀ q ∈ b_ext :: ((c :: lo).take hi.length ++ hi), q < N := by
    intro q hq
    simp only [List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | hq | hq
    · exact hlt_b
    · rcases List.mem_cons.mp ((List.take_sublist hi.length (c :: lo)).subset hq) with rfl | h'
      · exact hlt_c
      · exact hlt_lo q h'
    · exact hlt_hi q hq
  have hnd_lo_step : (c :: (hi.take lo.length ++ lo)).Nodup := by
    rw [List.nodup_cons, List.nodup_append]
    have hsub := List.take_sublist lo.length hi
    refine ⟨?_, hnd_hi.sublist hsub, hnd_lo, ?_⟩
    · simp only [List.mem_append, not_or]
      exact ⟨fun h => hc_nhi (hsub.subset h), hc_nlo⟩
    · intro x hx y hy hxy
      exact hdisj y hy x (hsub.subset hx) hxy.symm
  have hlt_lo_step : ∀ q ∈ c :: (hi.take lo.length ++ lo), q < N := by
    intro q hq
    simp only [List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | hq | hq
    · exact hlt_c
    · exact hlt_hi q ((List.take_sublist lo.length hi).subset hq)
    · exact hlt_lo q hq
  exact ⟨hlo, hhi, hbh, hbl, hb_nhi, hnd_lo, hnd_hi, hdisj, hlt_c, hlt_b, hlt_lo, hlt_hi,
    hnd_trig, hlt_trig, hnd_hi_step, hlt_hi_step, hnd_lo_step, hlt_lo_step⟩

theorem ctrlInc1BorrCodes_isClassical {N c b_ext : ℕ} {reg : List ℕ}
    (hnd : (c :: b_ext :: reg).Nodup) (hlt : ∀ q ∈ c :: b_ext :: reg, q < N) :
    IsClassical N (ctrlInc1BorrCodes c reg b_ext) := by
  rcases reg with _ | ⟨r₀, _ | ⟨r₁, _ | ⟨r₂, rs⟩⟩⟩
  · intro _ h; simp [ctrlInc1BorrCodes] at h
  · intro g hg; simp only [ctrlInc1BorrCodes, List.mem_singleton] at hg; subst hg
    have hne : r₀ ≠ c := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
    refine ⟨rfl, by simp, by simp [hne], fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact hlt _ (by simp)
  · intro g hg
    simp only [ctrlInc1BorrCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
    have hnd_cr : [c, r₀, r₁].Nodup :=
      hnd.sublist (List.Sublist.cons_cons c (List.sublist_cons_self b_ext _))
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd_cr
    rcases hg with rfl | rfl
    · refine ⟨rfl, by simp, by simp [Ne.symm hnd_cr.1.2, Ne.symm hnd_cr.2.1, hnd_cr.1.1],
        fun q hq => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> exact hlt _ (by simp)
    · refine ⟨rfl, by simp, by simp [Ne.symm hnd_cr.1.1], fun q hq => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact hlt _ (by simp)
  · set reg := r₀ :: r₁ :: r₂ :: rs
    obtain ⟨_, _, hbh, hbl, hb_nhi, _, _, _, _, hlt_b, _, hlt_hi,
      hnd_trig, hlt_trig, hnd_hi_step, hlt_hi_step, hnd_lo_step, hlt_lo_step⟩ :=
      ctrlInc1Borr_split_wf (reg := reg) (by simp [reg]) hnd hlt
    set k := reg.length / 2
    set lo := reg.take k
    set hi := reg.drop k
    have hcn := ctrlNotLayerCodes_isClassical hlt_b hb_nhi hlt_hi
    have hdec := ctrlDecCodes_isClassical hbh hnd_hi_step hlt_hi_step
    have hinc := ctrlIncCodes_isClassical hbh hnd_hi_step hlt_hi_step
    have htrig := mctOneBorrAny_isClassical hnd_trig hlt_trig
    have hlo_cls := ctrlIncCodes_isClassical hbl hnd_lo_step hlt_lo_step
    have hdef : ctrlInc1BorrCodes c reg b_ext =
        ctrlNotLayerCodes b_ext hi ++ ctrlDecCodes b_ext hi ((c :: lo).take hi.length) ++
        mctOneBorrAny (c :: lo) (hi.getD 0 0) b_ext ++
        ctrlIncCodes b_ext hi ((c :: lo).take hi.length) ++
        mctOneBorrAny (c :: lo) (hi.getD 0 0) b_ext ++
        ctrlNotLayerCodes b_ext hi ++ ctrlIncCodes c lo (hi.take lo.length) := rfl
    rw [hdef]
    simp only [IsClassical.append]
    exact ⟨⟨⟨⟨⟨⟨hcn, hdec⟩, htrig⟩, hinc⟩, htrig⟩, hcn⟩, hlo_cls⟩

private theorem list_all_congr {α : Type*} {l : List α} {f g : α → Bool}
    (h : ∀ a ∈ l, f a = g a) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons u us ih =>
    simp only [List.all_cons, h u (List.mem_cons_self ..),
      ih fun v hv => h v (List.mem_cons_of_mem _ hv)]

/-- **Exact semantics of `ctrlInc1BorrCodes`**: increments `reg` mod `2^|reg|` iff `readBit x c`,
preserving `c`, the dirty borrowed qubit `b_ext`, and every wire outside `reg`. -/
theorem classicalRun_ctrlInc1BorrCodes {N c b_ext : ℕ} {reg : List ℕ}
    (hnd : (c :: b_ext :: reg).Nodup) (hlt : ∀ q ∈ c :: b_ext :: reg, q < N)
    (x : Fin N → Bool) :
    let y := classicalRun (ctrlInc1BorrCodes c reg b_ext) x
    regVal reg y = (if readBit x c then (regVal reg x + 1) % 2 ^ reg.length else regVal reg x) ∧
    (∀ q, q ∉ reg → readBit y q = readBit x q) := by
  rcases reg with _ | ⟨r₀, _ | ⟨r₁, _ | ⟨r₂, rs⟩⟩⟩
  · simp [ctrlInc1BorrCodes, regVal_nil]
  · have hrc : r₀ ≠ c := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
    have hr0 : r₀ < N := hlt r₀ (by simp)
    refine ⟨?_, ?_⟩
    · simp only [ctrlInc1BorrCodes, List.length_cons, List.length_nil, regVal_cons,
        regVal_nil, mul_zero, add_zero, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
        target_mk, controls_mk, hr0, and_true, decide_true, Bool.true_and, List.all_cons,
        List.all_nil, Bool.and_true]
      cases readBit x c <;> cases readBit x r₀ <;> decide
    · intro q hq
      have hqr : q ≠ r₀ := fun h => hq (by simp [h])
      simp [ctrlInc1BorrCodes, readBit_classicalStep, hqr]
  · have hnd_cr : [c, r₀, r₁].Nodup :=
      hnd.sublist (List.Sublist.cons_cons c (List.sublist_cons_self b_ext _))
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd_cr
    have hr0 : r₀ < N := hlt r₀ (by simp)
    have hr1 : r₁ < N := hlt r₁ (by simp)
    have h10 : r₁ ≠ r₀ := Ne.symm hnd_cr.2.1
    have h01 : r₀ ≠ r₁ := hnd_cr.2.1
    have hc1 : c ≠ r₁ := hnd_cr.1.2
    refine ⟨?_, ?_⟩
    · simp only [ctrlInc1BorrCodes, List.length_cons, List.length_nil, regVal_cons, regVal_nil,
        mul_zero, add_zero, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
        target_mk, controls_mk, hr0, hr1, and_true, decide_true, Bool.true_and, List.all_cons,
        List.all_nil, Bool.and_true, h01, h10, hc1, decide_false, Bool.false_and,
        Bool.xor_false]
      cases readBit x c <;> cases readBit x r₀ <;> cases readBit x r₁ <;> decide
    · intro q hq
      have hq0 : q ≠ r₀ := fun h => hq (by simp [h])
      have hq1 : q ≠ r₁ := fun h => hq (by simp [h])
      simp [ctrlInc1BorrCodes, readBit_classicalStep, hq0, hq1]
  · set reg := r₀ :: r₁ :: r₂ :: rs
    obtain ⟨hlo, hhi, hbh, hbl, hb_nhi, hnd_lo, hnd_hi, hdisj, hlt_c, hlt_b, hlt_lo, hlt_hi,
      hnd_trig, hlt_trig, hnd_hi_step, hlt_hi_step, hnd_lo_step, hlt_lo_step⟩ :=
      ctrlInc1Borr_split_wf (reg := reg) (by simp [reg]) hnd hlt
    set k := reg.length / 2
    set lo := reg.take k
    set hi := reg.drop k
    have hreg_eq : lo ++ hi = reg := List.take_append_drop k reg
    obtain ⟨hc_ne_b, hc_nlo, hc_nhi, hb_nlo, _, _, _, _⟩ := split_nodup_facts hnd k
    set trig := mctOneBorrAny (c :: lo) (hi.getD 0 0) b_ext
    set borr_hi := (c :: lo).take hi.length
    set inc_hi := ctrlNotLayerCodes b_ext hi ++ ctrlDecCodes b_ext hi borr_hi ++
      trig ++ ctrlIncCodes b_ext hi borr_hi ++ trig ++ ctrlNotLayerCodes b_ext hi
    set inc_lo := ctrlIncCodes c lo (hi.take lo.length)
    set t := (c :: lo).all (readBit x)
    have hstep1 := classicalRun_dirtyTrigger_inc hlt_b hb_nhi hnd_hi hlt_hi x t
      (fun z => classicalRun_ctrlDecCodes hbh hnd_hi_step hlt_hi_step z)
      (fun z => classicalRun_ctrlIncCodes hbh hnd_hi_step hlt_hi_step z)
      (fun z hz => by
        rw [classicalRun_mctOneBorrAny hnd_trig hlt_trig z]
        congr 2
        have hall : (c :: lo).all (readBit z) = (c :: lo).all (readBit x) := by
          simp only [List.all_cons, hz c hc_nhi hc_ne_b]
          congr 1
          exact list_all_congr fun q hq =>
            hz q (fun h => hdisj q hq q h rfl) (fun h => hb_nlo (h ▸ hq))
        exact hall)
    set x₁ := classicalRun inc_hi x
    obtain ⟨h1hi, h1o⟩ := hstep1
    change regVal hi x₁ = (regVal hi x + if t = true then 1 else 0) % 2 ^ hi.length at h1hi
    change ∀ q, q ∉ hi → readBit x₁ q = readBit x q at h1o
    have h1c : readBit x₁ c = readBit x c := h1o c hc_nhi
    have h1lo : regVal lo x₁ = regVal lo x := regVal_congr fun q hq =>
      h1o q fun h => hdisj q hq q h rfl
    obtain ⟨h2lo, h2o⟩ := classicalRun_ctrlIncCodes hbl hnd_lo_step hlt_lo_step x₁
    set y := classicalRun inc_lo x₁
    have h2hi : regVal hi y = regVal hi x₁ := regVal_congr fun q hq =>
      h2o q fun h => hdisj q h q hq rfl
    have hy_eq : classicalRun (ctrlInc1BorrCodes c reg b_ext) x = y := by
      have hdef : ctrlInc1BorrCodes c reg b_ext = inc_hi ++ inc_lo := rfl
      rw [hdef, classicalRun_append]
    rw [hy_eq]
    refine ⟨?_, fun q hq => ?_⟩
    · rw [show regVal reg y = regVal lo y + 2 ^ lo.length * regVal hi y by
          rw [← hreg_eq, regVal_append],
        show regVal reg x = regVal lo x + 2 ^ lo.length * regVal hi x by
          rw [← hreg_eq, regVal_append],
        show reg.length = lo.length + hi.length by rw [← hreg_eq, List.length_append],
        h2lo, h1c, h1lo, h2hi, h1hi]
      have ht_iff : t = true ↔ readBit x c = true ∧ regVal lo x = 2 ^ lo.length - 1 := by
        simp only [t, List.all_cons, Bool.and_eq_true, regVal_all_eq_true_iff]
      cases hxc : readBit x c
      · have htf : t = false := by cases ht' : t <;> simp_all
        simp only [htf, Bool.false_eq_true, ↓reduceIte, add_zero, Nat.mod_eq_of_lt (regVal_lt hi x)]
      · simp only [↓reduceIte]
        have h1lt : 1 < 2 ^ lo.length := by
          have hk1 : 1 ≤ lo.length := by
            have hr3 : 3 ≤ reg.length := by simp [reg]
            change lo.length = reg.length / 2 at hlo
            omega
          calc 1 < 2 ^ 1 := by norm_num
            _ ≤ 2 ^ lo.length := Nat.pow_le_pow_right (by norm_num) hk1
        have hcarry_eq : (if t = true then 1 else 0) =
            (if 2 ^ lo.length ≤ 1 + regVal lo x then 1 else 0) := by
          have hLlt := regVal_lt lo x
          have ht_le : t = true ↔ 2 ^ lo.length ≤ 1 + regVal lo x := by
            rw [ht_iff]; simp only [hxc, true_and]; omega
          by_cases hle : 2 ^ lo.length ≤ 1 + regVal lo x
          · simp [ht_le.mpr hle, hle]
          · have htf : t = false := by cases ht' : t <;> simp_all
            simp [htf, hle]
        rw [hcarry_eq, Nat.add_comm (regVal lo x) 1]
        exact add_split_mod h1lt (regVal_lt lo x) (regVal_lt hi x)
    · have hqlo : q ∉ lo := fun h => hq (List.mem_of_mem_take h)
      have hqhi : q ∉ hi := fun h => hq (List.mem_of_mem_drop h)
      rw [h2o q hqlo, h1o q hqhi]

/-! ### `addMToNCodes` & `subMToNCodes` (`1 ≤ m ≤ n`, 1 dirty borrowed qubit) -/

/-- Uncontrolled addition of `m`-bit register `a` into `n`-bit register `reg` (`1 ≤ m ≤ n`),
using 1 dirty borrowed qubit `b_ext` (`0` ancillas, `≤ 110 n` `{NOT, CNOT, Toffoli}` gates). -/
def addMToNCodes (a reg : List ℕ) (b_ext : ℕ) : List GateCode :=
  let m := a.length
  let lo := reg.take m
  let hi := reg.drop m
  if hi.length = 0 then ttkAddCodes a lo
  else if hi.length = 1 then
    ttkCarryCodes a lo (hi.getD 0 0) ++ ttkAddCodes a lo
  else
    let trig := ttkCarryCodes a lo b_ext
    let a0 := a.getD 0 0
    let decHi := notLayerCodes hi ++ ctrlInc1BorrCodes b_ext hi a0 ++ notLayerCodes hi
    let incHi := ctrlInc1BorrCodes b_ext hi a0
    let stepHi := ctrlNotLayerCodes b_ext hi ++ decHi ++ trig ++ incHi ++ trig ++
      ctrlNotLayerCodes b_ext hi
    stepHi ++ ttkAddCodes a lo

/-- Uncontrolled subtraction of `m`-bit register `a` from `n`-bit register `reg` (`1 ≤ m ≤ n`),
using 1 dirty borrowed qubit `b_ext` (`0` ancillas, `≤ 112 n` `{NOT, CNOT, Toffoli}` gates). -/
def subMToNCodes (a reg : List ℕ) (b_ext : ℕ) : List GateCode :=
  notLayerCodes reg ++ addMToNCodes a reg b_ext ++ notLayerCodes reg

theorem addMToNCodes_length (a reg : List ℕ) (b_ext : ℕ)
    (ha1 : 1 ≤ a.length) (hle : a.length ≤ reg.length) :
    (addMToNCodes a reg b_ext).length ≤ 110 * reg.length := by
  dsimp only [addMToNCodes]
  split_ifs with h0 h1
  · have := ttkAddCodes_length a (reg.take a.length)
    omega
  · simp only [List.length_append]
    have h1' := ttkCarryCodes_length a (reg.take a.length) ((reg.drop a.length).getD 0 0)
    have h2' := ttkAddCodes_length a (reg.take a.length)
    omega
  · simp only [List.length_append, ctrlNotLayerCodes_length, notLayerCodes_length]
    have hhi : (reg.drop a.length).length = reg.length - a.length := List.length_drop
    have h1' := ctrlInc1BorrCodes_length b_ext (reg.drop a.length) (a.getD 0 0)
    have h2' := ttkCarryCodes_length a (reg.take a.length) b_ext
    have h3' := ttkAddCodes_length a (reg.take a.length)
    omega

theorem subMToNCodes_length (a reg : List ℕ) (b_ext : ℕ)
    (ha1 : 1 ≤ a.length) (hle : a.length ≤ reg.length) :
    (subMToNCodes a reg b_ext).length ≤ 112 * reg.length := by
  unfold subMToNCodes
  simp only [List.length_append, notLayerCodes_length]
  have := addMToNCodes_length a reg b_ext ha1 hle
  omega

/-- Helper packaging `Nodup` facts for `b_ext :: (a ++ (lo ++ hi))`. -/
private theorem addMToN_nodup_facts {b_ext : ℕ} {a reg : List ℕ}
    (hnd : (b_ext :: (a ++ reg)).Nodup) :
    let lo := reg.take a.length
    let hi := reg.drop a.length
    b_ext ∉ a ∧ b_ext ∉ lo ∧ b_ext ∉ hi ∧
      a.Nodup ∧ lo.Nodup ∧ hi.Nodup ∧
      (∀ x ∈ a, ∀ y ∈ lo, x ≠ y) ∧ (∀ x ∈ a, ∀ y ∈ hi, x ≠ y) ∧
      (∀ x ∈ lo, ∀ y ∈ hi, x ≠ y) := by
  intro lo hi
  have hreg_eq : lo ++ hi = reg := List.take_append_drop a.length reg
  rw [← hreg_eq, List.nodup_cons, List.nodup_append, List.nodup_append] at hnd
  rcases hnd with ⟨hb_not, hnda, ⟨hndlo, hndhi, hdisj_lh⟩, hdisj_ar⟩
  simp only [List.mem_append, not_or] at hb_not
  refine ⟨hb_not.1, hb_not.2.1, hb_not.2.2, hnda, hndlo, hndhi, ?_, ?_, hdisj_lh⟩
  · intro x hx y hy; exact hdisj_ar x hx y (List.mem_append_left _ hy)
  · intro x hx y hy; exact hdisj_ar x hx y (List.mem_append_right _ hy)

theorem addMToNCodes_isClassical {N b_ext : ℕ} {a reg : List ℕ}
    (ha1 : 1 ≤ a.length) (hle : a.length ≤ reg.length)
    (hnd : (b_ext :: (a ++ reg)).Nodup) (hlt : ∀ q ∈ b_ext :: (a ++ reg), q < N) :
    IsClassical N (addMToNCodes a reg b_ext) := by
  set lo := reg.take a.length
  set hi := reg.drop a.length
  have hlo : a.length = lo.length := (List.length_take_of_le hle).symm
  obtain ⟨hb_na, hb_nlo, hb_nhi, hnda, hndlo, hndhi, hdisj_al, hdisj_ah, hdisj_lh⟩ :=
    addMToN_nodup_facts hnd
  have hlt_b : b_ext < N := hlt b_ext (by simp)
  have hlt_a : ∀ q ∈ a, q < N := fun q hq => hlt q (by simp [hq])
  have hlt_lo : ∀ q ∈ lo, q < N := fun q hq => hlt q (by simp [List.mem_of_mem_take hq])
  have hlt_hi : ∀ q ∈ hi, q < N := fun q hq => hlt q (by simp [List.mem_of_mem_drop hq])
  have hnd_al : (a ++ lo).Nodup := List.nodup_append.mpr ⟨hnda, hndlo, hdisj_al⟩
  have hlt_al : ∀ q ∈ a ++ lo, q < N := fun q hq =>
    (List.mem_append.mp hq).elim (hlt_a q) (hlt_lo q)
  have hadd_cls := ttkAddCodes_isClassical hlo hnd_al hlt_al
  dsimp only [addMToNCodes]
  split_ifs with h0 h1
  · exact hadd_cls
  · have hhi_len : hi.length = 1 := h1
    have hhi0 : hi.getD 0 0 ∈ hi := getD_mem_list (by omega)
    have hnd_c : (hi.getD 0 0 :: (a ++ lo)).Nodup := by
      rw [List.nodup_cons]
      refine ⟨fun h => (List.mem_append.mp h).elim
        (fun ha => hdisj_ah _ ha _ hhi0 rfl) (fun hl => hdisj_lh _ hl _ hhi0 rfl), hnd_al⟩
    have hlt_c : ∀ q ∈ hi.getD 0 0 :: (a ++ lo), q < N := fun q hq =>
      (List.mem_cons.mp hq).elim (fun h => h ▸ hlt_hi _ hhi0) (hlt_al q)
    exact IsClassical.append.mpr ⟨ttkCarryCodes_isClassical hlo hnd_c hlt_c, hadd_cls⟩
  · have ha0 : a.getD 0 0 ∈ a := getD_mem_list (by omega)
    have hnd_trig : (b_ext :: (a ++ lo)).Nodup :=
      List.nodup_cons.mpr ⟨fun h => (List.mem_append.mp h).elim hb_na hb_nlo, hnd_al⟩
    have hlt_trig : ∀ q ∈ b_ext :: (a ++ lo), q < N := fun q hq =>
      (List.mem_cons.mp hq).elim (fun h => h ▸ hlt_b) (hlt_al q)
    have hnd_inc : (b_ext :: a.getD 0 0 :: hi).Nodup := by
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, fun h => hdisj_ah _ ha0 _ h rfl, hndhi⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => hb_na (h ▸ ha0), hb_nhi⟩
    have hlt_inc : ∀ q ∈ b_ext :: a.getD 0 0 :: hi, q < N := fun q hq => by
      simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | hq
      · exact hlt_b
      · exact hlt_a _ ha0
      · exact hlt_hi q hq
    have hcn := ctrlNotLayerCodes_isClassical hlt_b hb_nhi hlt_hi
    have hnh := notLayerCodes_isClassical hlt_hi
    have hinc := ctrlInc1BorrCodes_isClassical hnd_inc hlt_inc
    have htrig := ttkCarryCodes_isClassical hlo hnd_trig hlt_trig
    simp only [IsClassical.append]
    exact ⟨⟨⟨⟨⟨⟨hcn, ⟨⟨hnh, hinc⟩, hnh⟩⟩, htrig⟩, hinc⟩, htrig⟩, hcn⟩, hadd_cls⟩

/-- **Exact semantics of `addMToNCodes`**: adds `m`-bit `a` into `n`-bit `reg` (`1 ≤ m ≤ n`)
mod `2^n`, restoring `a`, the 1 dirty borrowed qubit `b_ext`, and all wires outside `reg`. -/
theorem classicalRun_addMToNCodes {N b_ext : ℕ} {a reg : List ℕ}
    (ha1 : 1 ≤ a.length) (hle : a.length ≤ reg.length)
    (hnd : (b_ext :: (a ++ reg)).Nodup) (hlt : ∀ q ∈ b_ext :: (a ++ reg), q < N)
    (x : Fin N → Bool) :
    let y := classicalRun (addMToNCodes a reg b_ext) x
    regVal reg y = (regVal reg x + regVal a x) % 2 ^ reg.length ∧
    (∀ q, q ∉ reg → readBit y q = readBit x q) := by
  set lo := reg.take a.length
  set hi := reg.drop a.length
  have hlo : a.length = lo.length := (List.length_take_of_le hle).symm
  have hreg_eq : lo ++ hi = reg := List.take_append_drop a.length reg
  obtain ⟨hb_na, hb_nlo, hb_nhi, hnda, hndlo, hndhi, hdisj_al, hdisj_ah, hdisj_lh⟩ :=
    addMToN_nodup_facts hnd
  have hlt_b : b_ext < N := hlt b_ext (by simp)
  have hlt_a : ∀ q ∈ a, q < N := fun q hq => hlt q (by simp [hq])
  have hlt_lo : ∀ q ∈ lo, q < N := fun q hq => hlt q (by simp [List.mem_of_mem_take hq])
  have hlt_hi : ∀ q ∈ hi, q < N := fun q hq => hlt q (by simp [List.mem_of_mem_drop hq])
  have hnd_al : (a ++ lo).Nodup := List.nodup_append.mpr ⟨hnda, hndlo, hdisj_al⟩
  have hlt_al : ∀ q ∈ a ++ lo, q < N := fun q hq =>
    (List.mem_append.mp hq).elim (hlt_a q) (hlt_lo q)
  dsimp only [addMToNCodes]
  split_ifs with h0 h1
  · have hhi_nil : hi = [] := List.eq_nil_of_length_eq_zero h0
    have hlo_eq : lo = reg := by rw [← hreg_eq, hhi_nil, List.append_nil]
    obtain ⟨_, hadd_b, hadd_o⟩ := classicalRun_ttkAddCodes hlo hnd_al hlt_al x
    refine ⟨?_, fun q hq => hadd_o q (hlo_eq ▸ hq)⟩
    change regVal reg (classicalRun (ttkAddCodes a lo) x) = _
    rw [← hlo_eq, hadd_b, hlo, Nat.add_comm]
  · have hhi1 : ∃ h₀, hi = [h₀] := List.length_eq_one_iff.mp h1
    obtain ⟨h₀, hh₀⟩ := hhi1
    have hhi0_eq : hi.getD 0 0 = h₀ := by simp [hh₀]
    have hhi0_mem : h₀ ∈ hi := by simp [hh₀]
    have hh₀_lt : h₀ < N := hlt_hi h₀ hhi0_mem
    have hnd_c : (h₀ :: (a ++ lo)).Nodup := by
      rw [List.nodup_cons]
      refine ⟨fun h => (List.mem_append.mp h).elim
        (fun ha => hdisj_ah _ ha _ hhi0_mem rfl) (fun hl => hdisj_lh _ hl _ hhi0_mem rfl), hnd_al⟩
    have hlt_c : ∀ q ∈ h₀ :: (a ++ lo), q < N := fun q hq =>
      (List.mem_cons.mp hq).elim (fun h => h ▸ hh₀_lt) (hlt_al q)
    change regVal reg (classicalRun (ttkCarryCodes a lo (hi.getD 0 0) ++ ttkAddCodes a lo) x) = _ ∧
      ∀ q, q ∉ reg →
        readBit (classicalRun (ttkCarryCodes a lo (hi.getD 0 0) ++ ttkAddCodes a lo) x) q =
          readBit x q
    rw [hhi0_eq, classicalRun_append, classicalRun_ttkCarryCodes hlo hnd_c hlt_c x]
    set x₁ := Function.update x ⟨h₀, hh₀_lt⟩
      (x ⟨h₀, hh₀_lt⟩ ^^ decide (2 ^ a.length ≤ regVal a x + regVal lo x))
    obtain ⟨_, hadd_lo, hadd_o⟩ := classicalRun_ttkAddCodes hlo hnd_al hlt_al x₁
    have hx₁_ne : ∀ q, q ≠ h₀ → readBit x₁ q = readBit x q := fun q hq => by
      by_cases hqN : q < N
      · rw [readBit_of_lt _ hqN, readBit_of_lt _ hqN]
        dsimp only [x₁]
        rw [Function.update_of_ne (fun h => hq (congrArg Fin.val h))]
      · rw [readBit_of_le _ (not_lt.mp hqN), readBit_of_le _ (not_lt.mp hqN)]
    have hx₁_a : regVal a x₁ = regVal a x :=
      regVal_congr fun q hq => hx₁_ne q fun h => hdisj_ah q hq h₀ hhi0_mem h
    have hx₁_lo : regVal lo x₁ = regVal lo x :=
      regVal_congr fun q hq => hx₁_ne q fun h => hdisj_lh q hq h₀ hhi0_mem h
    have h0_nlo : h₀ ∉ lo := fun h => hdisj_lh h₀ h h₀ hhi0_mem rfl
    refine ⟨?_, fun q hq => ?_⟩
    · rw [show regVal reg (classicalRun (ttkAddCodes a lo) x₁) =
            regVal lo (classicalRun (ttkAddCodes a lo) x₁) +
              2 ^ lo.length * regVal hi (classicalRun (ttkAddCodes a lo) x₁) by
            rw [← hreg_eq, regVal_append],
        show regVal reg x = regVal lo x + 2 ^ lo.length * regVal hi x by
            rw [← hreg_eq, regVal_append],
        show reg.length = lo.length + hi.length by rw [← hreg_eq, List.length_append],
        hadd_lo, hx₁_a, hx₁_lo, hlo, hh₀, regVal_cons, regVal_nil, regVal_cons, regVal_nil,
        mul_zero, add_zero, add_zero, hadd_o h₀ h0_nlo, readBit_of_lt _ hh₀_lt]
      dsimp only [x₁]
      simp only [Function.update_self, ← readBit_of_lt x hh₀_lt, hlo]
      have hH_bit : (if readBit x h₀ ^^ decide (2 ^ lo.length ≤ regVal a x + regVal lo x)
            then 1 else 0) =
          ((if readBit x h₀ then 1 else 0) +
            if 2 ^ lo.length ≤ regVal a x + regVal lo x then 1 else 0) % 2 := by
        by_cases hc : 2 ^ lo.length ≤ regVal a x + regVal lo x <;>
          cases readBit x h₀ <;> simp [hc]
      rw [hH_bit, show (2 : ℕ) = 2 ^ [h₀].length by simp]
      exact add_split_mod (hlo ▸ regVal_lt a x) (regVal_lt lo x)
        (by simp; split_ifs <;> omega)
    · have hqlo : q ∉ lo := fun h => hq (List.mem_of_mem_take h)
      have hqh0 : q ≠ h₀ := fun h => hq (h ▸ List.mem_of_mem_drop hhi0_mem)
      rw [hadd_o q hqlo, hx₁_ne q hqh0]
  · have ha0 : a.getD 0 0 ∈ a := getD_mem_list (by omega)
    have hnd_trig : (b_ext :: (a ++ lo)).Nodup :=
      List.nodup_cons.mpr ⟨fun h => (List.mem_append.mp h).elim hb_na hb_nlo, hnd_al⟩
    have hlt_trig : ∀ q ∈ b_ext :: (a ++ lo), q < N := fun q hq =>
      (List.mem_cons.mp hq).elim (fun h => h ▸ hlt_b) (hlt_al q)
    have hnd_inc : (b_ext :: a.getD 0 0 :: hi).Nodup := by
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, fun h => hdisj_ah _ ha0 _ h rfl, hndhi⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => hb_na (h ▸ ha0), hb_nhi⟩
    have hlt_inc : ∀ q ∈ b_ext :: a.getD 0 0 :: hi, q < N := fun q hq => by
      simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | hq
      · exact hlt_b
      · exact hlt_a _ ha0
      · exact hlt_hi q hq
    set trig := ttkCarryCodes a lo b_ext
    set a0 := a.getD 0 0
    set decHi := notLayerCodes hi ++ ctrlInc1BorrCodes b_ext hi a0 ++ notLayerCodes hi
    set incHi := ctrlInc1BorrCodes b_ext hi a0
    set stepHi := ctrlNotLayerCodes b_ext hi ++ decHi ++ trig ++ incHi ++ trig ++
      ctrlNotLayerCodes b_ext hi
    set t := decide (2 ^ a.length ≤ regVal a x + regVal lo x)
    have hdec : ∀ z : Fin N → Bool,
        regVal hi (classicalRun decHi z) =
          (if readBit z b_ext then (regVal hi z + 2 ^ hi.length - 1) % 2 ^ hi.length
           else regVal hi z) ∧
        (∀ q, q ∉ hi → readBit (classicalRun decHi z) q = readBit z q) := fun z => by
      have hnot_out : ∀ (w : Fin N → Bool) (q : ℕ), q ∉ hi →
          readBit (classicalRun (notLayerCodes hi) w) q = readBit w q := fun w q hq => by
        by_cases hqN : q < N
        · rw [readBit_of_lt _ hqN, readBit_of_lt _ hqN, classicalRun_notLayerCodes hndhi hlt_hi]
          simp [show q ∉ List.drop a.length reg from hq]
        · rw [readBit_of_le _ (not_lt.mp hqN), readBit_of_le _ (not_lt.mp hqN)]
      set z₁ := classicalRun (notLayerCodes hi) z
      set z₂ := classicalRun incHi z₁
      obtain ⟨h2hi, h2o⟩ := classicalRun_ctrlInc1BorrCodes hnd_inc hlt_inc z₁
      change regVal hi z₂ =
        (if readBit z₁ b_ext = true then (regVal hi z₁ + 1) % 2 ^ hi.length else regVal hi z₁)
        at h2hi
      have hfull : classicalRun decHi z = classicalRun (notLayerCodes hi) z₂ := by
        simp [decHi, classicalRun_append, z₂, z₁, incHi]
      rw [hfull]
      refine ⟨?_, fun q hq => by rw [hnot_out z₂ q hq, h2o q hq, hnot_out z q hq]⟩
      have hlt_z : regVal hi z < 2 ^ hi.length := regVal_lt hi z
      have h1z : regVal hi z₁ = 2 ^ hi.length - 1 - regVal hi z := regVal_notLayer hndhi hlt_hi z
      have h2z : regVal hi (classicalRun (notLayerCodes hi) z₂) =
          2 ^ hi.length - 1 - regVal hi z₂ := regVal_notLayer hndhi hlt_hi z₂
      rw [h2z, h2hi, hnot_out z b_ext hb_nhi, h1z]
      cases readBit z b_ext
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte]
        exact mod_not_inc_not (Nat.two_pow_pos _) hlt_z
    have hstep1 := classicalRun_dirtyTrigger_inc hlt_b hb_nhi hndhi hlt_hi x t hdec
      (fun z => classicalRun_ctrlInc1BorrCodes hnd_inc hlt_inc z)
      (fun z hz => by
        rw [classicalRun_ttkCarryCodes hlo hnd_trig hlt_trig z]
        have hza : regVal a z = regVal a x := regVal_congr fun q hq =>
          hz q (fun h => hdisj_ah q hq q h rfl) (fun h => hb_na (h ▸ hq))
        have hzlo : regVal lo z = regVal lo x := regVal_congr fun q hq =>
          hz q (fun h => hdisj_lh q hq q h rfl) (fun h => hb_nlo (h ▸ hq))
        rw [hza, hzlo])
    set x₁ := classicalRun stepHi x
    obtain ⟨h1hi, h1o⟩ := hstep1
    change regVal hi x₁ = (regVal hi x + if t = true then 1 else 0) % 2 ^ hi.length at h1hi
    change ∀ q, q ∉ hi → readBit x₁ q = readBit x q at h1o
    have h1a : regVal a x₁ = regVal a x := regVal_congr fun q hq =>
      h1o q fun h => hdisj_ah q hq q h rfl
    have h1lo : regVal lo x₁ = regVal lo x := regVal_congr fun q hq =>
      h1o q fun h => hdisj_lh q hq q h rfl
    obtain ⟨_, h2lo, h2o⟩ := classicalRun_ttkAddCodes hlo hnd_al hlt_al x₁
    change regVal reg (classicalRun (stepHi ++ ttkAddCodes a lo) x) = _ ∧
      ∀ q, q ∉ reg → readBit (classicalRun (stepHi ++ ttkAddCodes a lo) x) q = readBit x q
    rw [classicalRun_append]
    have h2hi : regVal hi (classicalRun (ttkAddCodes a lo) x₁) = regVal hi x₁ :=
      regVal_congr fun q hq => h2o q fun h => hdisj_lh q h q hq rfl
    refine ⟨?_, fun q hq => ?_⟩
    · rw [show regVal reg (classicalRun (ttkAddCodes a lo) x₁) =
            regVal lo (classicalRun (ttkAddCodes a lo) x₁) +
              2 ^ lo.length * regVal hi (classicalRun (ttkAddCodes a lo) x₁) by
            rw [← hreg_eq, regVal_append],
        show regVal reg x = regVal lo x + 2 ^ lo.length * regVal hi x by
            rw [← hreg_eq, regVal_append],
        show reg.length = lo.length + hi.length by rw [← hreg_eq, List.length_append],
        h2lo, h1a, h1lo, h2hi, h1hi, hlo]
      have ht_ite : (if t = true then 1 else 0) =
          (if 2 ^ lo.length ≤ regVal a x + regVal lo x then 1 else 0) := by
        simp [t, hlo]
      rw [ht_ite]
      exact add_split_mod (hlo ▸ regVal_lt a x) (regVal_lt lo x) (regVal_lt hi x)
    · have hqlo : q ∉ lo := fun h => hq (List.mem_of_mem_take h)
      have hqhi : q ∉ hi := fun h => hq (List.mem_of_mem_drop h)
      rw [h2o q hqlo, h1o q hqhi]

theorem subMToNCodes_isClassical {N b_ext : ℕ} {a reg : List ℕ}
    (ha1 : 1 ≤ a.length) (hle : a.length ≤ reg.length)
    (hnd : (b_ext :: (a ++ reg)).Nodup) (hlt : ∀ q ∈ b_ext :: (a ++ reg), q < N) :
    IsClassical N (subMToNCodes a reg b_ext) := by
  have hnr : IsClassical N (notLayerCodes reg) :=
    notLayerCodes_isClassical fun q hq => hlt q (by simp [hq])
  simp only [subMToNCodes, IsClassical.append]
  exact ⟨⟨hnr, addMToNCodes_isClassical ha1 hle hnd hlt⟩, hnr⟩

/-- **Exact semantics of `subMToNCodes`**: subtracts `m`-bit `a` from `n`-bit `reg` (`1 ≤ m ≤ n`)
mod `2^n`, restoring `a`, the 1 dirty borrowed qubit `b_ext`, and all wires outside `reg`. -/
theorem classicalRun_subMToNCodes {N b_ext : ℕ} {a reg : List ℕ}
    (ha1 : 1 ≤ a.length) (hle : a.length ≤ reg.length)
    (hnd : (b_ext :: (a ++ reg)).Nodup) (hlt : ∀ q ∈ b_ext :: (a ++ reg), q < N)
    (x : Fin N → Bool) :
    let y := classicalRun (subMToNCodes a reg b_ext) x
    regVal reg y = (regVal reg x + 2 ^ reg.length - regVal a x) % 2 ^ reg.length ∧
    (∀ q, q ∉ reg → readBit y q = readBit x q) := by
  have hnd_ar : (a ++ reg).Nodup := (List.nodup_cons.mp hnd).2
  have hndr : reg.Nodup := (List.nodup_append.mp hnd_ar).2.1
  have hltr : ∀ q ∈ reg, q < N := fun q hq => hlt q (by simp [hq])
  have hnot_out : ∀ (w : Fin N → Bool) (q : ℕ), q ∉ reg →
      readBit (classicalRun (notLayerCodes reg) w) q = readBit w q := fun w q hq => by
    by_cases hqN : q < N
    · rw [readBit_of_lt _ hqN, readBit_of_lt _ hqN, classicalRun_notLayerCodes hndr hltr]
      simp [hq]
    · rw [readBit_of_le _ (not_lt.mp hqN), readBit_of_le _ (not_lt.mp hqN)]
  set x₁ := classicalRun (notLayerCodes reg) x
  set x₂ := classicalRun (addMToNCodes a reg b_ext) x₁
  set y := classicalRun (notLayerCodes reg) x₂
  have h1a : regVal a x₁ = regVal a x := regVal_congr fun q hq =>
    hnot_out x q fun hr => (List.nodup_append.mp hnd_ar).2.2 q hq q hr rfl
  obtain ⟨h2r, h2o⟩ := classicalRun_addMToNCodes ha1 hle hnd hlt x₁
  have hy_eq : classicalRun (subMToNCodes a reg b_ext) x = y := by
    simp [subMToNCodes, classicalRun_append, y, x₂, x₁]
  rw [hy_eq]
  refine ⟨?_, fun q hq => by rw [hnot_out x₂ q hq, h2o q hq, hnot_out x q hq]⟩
  rw [regVal_notLayer hndr hltr x₂, h2r, h1a, regVal_notLayer hndr hltr x]
  set M := 2 ^ reg.length
  have hA : regVal a x < M :=
    lt_of_lt_of_le (regVal_lt a x) (Nat.pow_le_pow_right (by norm_num) hle)
  have hB : regVal reg x < M := regVal_lt reg x
  by_cases hle' : regVal a x ≤ regVal reg x
  · have hmod : (M - 1 - regVal reg x + regVal a x) % M = M - 1 - regVal reg x + regVal a x :=
      Nat.mod_eq_of_lt (by omega)
    have hmod2 : (regVal reg x + M - regVal a x) % M = regVal reg x - regVal a x := by
      conv_lhs => rw [show regVal reg x + M - regVal a x = (regVal reg x - regVal a x) + M by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, hmod2]; omega
  · have hmod : (M - 1 - regVal reg x + regVal a x) % M = regVal a x - regVal reg x - 1 := by
      conv_lhs =>
        rw [show M - 1 - regVal reg x + regVal a x = (regVal a x - regVal reg x - 1) + M by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hmod2 : (regVal reg x + M - regVal a x) % M = regVal reg x + M - regVal a x :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod, hmod2]; omega

end Papers.arxiv_2309_09350
