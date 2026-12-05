module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaewoo Park, Chenghao Quan, Hyungon Moon,
   Jongeun Lee, "Hyperdimensional Computing as a Rescue for Efficient Privacy-Preserving Machine
   Learning-as-a-Service", arXiv:2310.06840, https://arxiv.org/abs/2310.06840. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06840.ReduceSum
public import CslibFrontier.Crypto.Protocols.PKE.ExplicitCoin
public import CslibFrontier.Languages.Probabilistic.Vector

import CslibFrontier.Crypto.Game.Hybrid
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Range

/-!
# Honest-but-Curious Client-Data Confidentiality for Multi-Ciphertext HE-HDC

This module formalizes the honest-but-curious threat model (Section III.C, `main.tex:346–350`)
and client-side encrypted query privacy of the HE-HDC protocol (Section IV.A–IV.B,
`main.tex:364–375, 436–446`) directly on `CslibFrontier`'s probabilistic cryptography framework
(`Cslib.Crypto.Protocols.ExplicitCoinPKE`, `Cslib.OracleComp.pi`, and
`Cslib.Crypto.Game.advantage_hybrid_le`).

## Main definitions

* `encryptChunks`: independent public-key encryption of `k` plaintext query chunks under `pk`.
* `serverViewGame`: honest-but-curious MLaaS server distinguishing game receiving `(pk, cts)`
  for one of two `k`-chunk encrypted queries (`main.tex:349, 368`).
* `serverViewAdvantage`: distinguishing advantage of an honest-but-curious server adversary.
* `hopAdversary`: explicit single-ciphertext IND-CPA reduction adversary for hop `j : Fin k`.
* `heHdcClientChunks`: end-to-end client-side random projection encoding, chunk packing, and
  plaintext encoding (`main.tex:210, 368, 436–445`).

## Main results

* `serverViewAdvantage_le_sum_indCpaAdvantage`: exact `k`-hybrid reduction bounding the
  honest-but-curious server's distinguishing advantage by the sum of `k` single-ciphertext
  `ExplicitCoinPKE.indCpaAdvantage` terms.
* `serverViewAdvantage_le_mul_indCpaAdvantage`: uniform bound `≤ k * ε` when single-ciphertext
  IND-CPA advantage is at most `ε`.
* `heHdc_client_privacy_case1` and `heHdc_client_privacy`: client input confidentiality for
  HE-HDC queries in Case 1 (`k = 1`, bound `≤ ε`) and general Case 2 (`k = ⌈2D / N⌉`,
  bound `≤ k * ε`).
-/

public section

namespace Papers.arxiv_2310_06840

open scoped NNReal

/-- Independently encrypt `k` query plaintext chunks under public key `pk`
(`main.tex:368, 436–445`). -/
def encryptChunks {PK SK M R CT : Type}
    (P : Cslib.Crypto.Protocols.ExplicitCoinPKE PK SK M R CT) (pk : PK) {k : ℕ}
    (chunks : Fin k → M) : Cslib.ProbComp (Fin k → CT) :=
  Cslib.OracleComp.pi fun j : Fin k ↦ P.encrypt pk (chunks j)

/-- Hybrid message vector replacing the first `t` chunks of `m₀` with those of `m₁`. -/
def hybridChunks {M : Type} {k : ℕ} (m₀ m₁ : Fin k → M) (t : ℕ) : Fin k → M :=
  fun j ↦ if j.val < t then m₁ j else m₀ j

/-- Honest-but-curious server distinguishing game on `k` encrypted query chunks
(`main.tex:349, 368`): the client generates `(pk, sk)`, encrypts the `k` chunks of either `m₀`
(`bit = false`) or `m₁` (`bit = true`), and sends `(pk, cts)` — never `sk` — to the server
adversary `A`. -/
def serverViewGame {PK SK M R CT : Type}
    (P : Cslib.Crypto.Protocols.ExplicitCoinPKE PK SK M R CT) {k : ℕ}
    (m₀ m₁ : Fin k → M) (bit : Bool)
    (A : PK → (Fin k → CT) → Cslib.ProbComp Bool) : Cslib.ProbComp Bool := do
  let (pk, _) ← P.keyGen
  let cts ← encryptChunks P pk (if bit then m₁ else m₀)
  A pk cts

/-- Honest-but-curious server distinguishing advantage between two `k`-chunk queries `m₀, m₁`. -/
noncomputable def serverViewAdvantage {PK SK M R CT : Type}
    (P : Cslib.Crypto.Protocols.ExplicitCoinPKE PK SK M R CT) {k : ℕ}
    (m₀ m₁ : Fin k → M) (A : PK → (Fin k → CT) → Cslib.ProbComp Bool) : ℝ≥0 :=
  Cslib.Crypto.Game.advantage
    (Cslib.ProbComp.eval (serverViewGame P m₀ m₁ false A))
    (Cslib.ProbComp.eval (serverViewGame P m₀ m₁ true A))

/-- Single-ciphertext IND-CPA reduction adversary for hop `j : Fin k`: encrypts all remaining
chunks according to `hybridChunks m₀ m₁ j.val`, splices the challenge ciphertext into slot `j`,
and invokes the server distinguisher `A`. -/
def hopAdversary {PK SK M R CT : Type}
    (P : Cslib.Crypto.Protocols.ExplicitCoinPKE PK SK M R CT) {k : ℕ}
    (m₀ m₁ : Fin k → M) (j : Fin k)
    (A : PK → (Fin k → CT) → Cslib.ProbComp Bool)
    (pk : PK) (challenge : CT) : Cslib.ProbComp Bool := do
  let cts ← encryptChunks P pk (hybridChunks m₀ m₁ j.val)
  A pk (Function.update cts j challenge)

private def hybridServerGame {PK SK M R CT : Type}
    (P : Cslib.Crypto.Protocols.ExplicitCoinPKE PK SK M R CT) {k : ℕ}
    (m₀ m₁ : Fin k → M) (A : PK → (Fin k → CT) → Cslib.ProbComp Bool)
    (t : ℕ) : Cslib.ProbComp Bool := do
  let (pk, _) ← P.keyGen
  let cts ← encryptChunks P pk (hybridChunks m₀ m₁ t)
  A pk cts

private theorem hybridChunks_zero {M : Type} {k : ℕ} (m₀ m₁ : Fin k → M) :
    hybridChunks m₀ m₁ 0 = m₀ := by
  funext j
  simp [hybridChunks]

private theorem hybridChunks_self {M : Type} {k : ℕ} (m₀ m₁ : Fin k → M) :
    hybridChunks m₀ m₁ k = m₁ := by
  funext j
  simp [hybridChunks, j.isLt]

private theorem map_update_pi_eq_of_eq_off {k : ℕ} {CT : Type}
    (p q : Fin k → Cslib.ProbComp CT) (j : Fin k) (c : CT)
    (hoff : ∀ i : Fin k, i ≠ j → p i = q i) :
    (Cslib.ProbComp.eval (Cslib.OracleComp.pi p)).map (fun r ↦ Function.update r j c) =
      (Cslib.ProbComp.eval (Cslib.OracleComp.pi q)).map (fun r ↦ Function.update r j c) := by
  let I : Finset (Fin k) := Finset.univ.erase j
  let extend : ((i : I) → CT) → (Fin k → CT) := fun r i ↦
    if h : i = j then c else r ⟨i, Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩⟩
  have hfac : ∀ r : Fin k → CT, Function.update r j c = extend (I.restrict r) := by
    intro r
    funext i
    dsimp only [extend, Finset.restrict]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have hmap : ∀ f : Fin k → Cslib.ProbComp CT,
      (Cslib.ProbComp.eval (Cslib.OracleComp.pi f)).map (fun r ↦ Function.update r j c) =
        ((Cslib.ProbComp.eval (Cslib.OracleComp.pi f)).map I.restrict).map extend := by
    intro f
    rw [PMF.map_comp]
    congr 1
    funext r
    exact hfac r
  rw [hmap p, hmap q, Cslib.ProbComp.eval_map_restrict_pi, Cslib.ProbComp.eval_map_restrict_pi]
  congr 1
  have hrest : I.restrict p = I.restrict q := by
    funext i
    have hne : i.1 ≠ j := (Finset.mem_erase.mp i.2).1
    exact hoff i.1 hne
  rw [hrest]

private theorem eval_indCpaGame_hopAdversary_false {PK SK M R CT : Type}
    (P : Cslib.Crypto.Protocols.ExplicitCoinPKE PK SK M R CT) {k : ℕ}
    (m₀ m₁ : Fin k → M) (j : Fin k)
    (A : PK → (Fin k → CT) → Cslib.ProbComp Bool) :
    Cslib.ProbComp.eval (P.indCpaGame (m₀ j) (m₁ j) false (hopAdversary P m₀ m₁ j A)) =
      Cslib.ProbComp.eval (hybridServerGame P m₀ m₁ A j.val) := by
  simp only [Cslib.Crypto.Protocols.ExplicitCoinPKE.indCpaGame, Bool.false_eq_true, ↓reduceIte,
    hopAdversary, hybridServerGame, encryptChunks, Cslib.ProbComp.eval_bind]
  refine congrArg (PMF.bind (Cslib.ProbComp.eval P.keyGen)) ?_
  funext keys
  let progs : Fin k → Cslib.ProbComp CT := fun i ↦ P.encrypt keys.1 (hybridChunks m₀ m₁ j.val i)
  have hprogs_j : progs j = P.encrypt keys.1 (m₀ j) := by
    simp [progs, hybridChunks]
  have hupd := Cslib.ProbComp.eval_bind_pi_update progs j
  rw [hprogs_j] at hupd
  have hstep :
      (Cslib.ProbComp.eval (P.encrypt keys.1 (m₀ j))).bind
        (fun c ↦ (Cslib.ProbComp.eval (Cslib.OracleComp.pi progs)).bind
          fun cts ↦ Cslib.ProbComp.eval (A keys.1 (Function.update cts j c))) =
      ((Cslib.ProbComp.eval (P.encrypt keys.1 (m₀ j))).bind
        (fun c ↦ (Cslib.ProbComp.eval (Cslib.OracleComp.pi progs)).map
          fun cts ↦ Function.update cts j c)).bind
        (fun cts ↦ Cslib.ProbComp.eval (A keys.1 cts)) := by
    rw [PMF.bind_bind]
    refine congrArg (PMF.bind (Cslib.ProbComp.eval (P.encrypt keys.1 (m₀ j)))) ?_
    funext c
    rw [PMF.bind_map]
    rfl
  change (Cslib.ProbComp.eval (P.encrypt keys.1 (m₀ j))).bind
      (fun c ↦ (Cslib.ProbComp.eval (Cslib.OracleComp.pi progs)).bind
        fun cts ↦ Cslib.ProbComp.eval (A keys.1 (Function.update cts j c))) =
    (Cslib.ProbComp.eval (Cslib.OracleComp.pi progs)).bind
      (fun cts ↦ Cslib.ProbComp.eval (A keys.1 cts))
  rw [hstep, hupd]

private theorem eval_indCpaGame_hopAdversary_true {PK SK M R CT : Type}
    (P : Cslib.Crypto.Protocols.ExplicitCoinPKE PK SK M R CT) {k : ℕ}
    (m₀ m₁ : Fin k → M) (j : Fin k)
    (A : PK → (Fin k → CT) → Cslib.ProbComp Bool) :
    Cslib.ProbComp.eval (P.indCpaGame (m₀ j) (m₁ j) true (hopAdversary P m₀ m₁ j A)) =
      Cslib.ProbComp.eval (hybridServerGame P m₀ m₁ A (j.val + 1)) := by
  simp only [Cslib.Crypto.Protocols.ExplicitCoinPKE.indCpaGame, ↓reduceIte,
    hopAdversary, hybridServerGame, encryptChunks, Cslib.ProbComp.eval_bind]
  refine congrArg (PMF.bind (Cslib.ProbComp.eval P.keyGen)) ?_
  funext keys
  let progs : Fin k → Cslib.ProbComp CT := fun i ↦ P.encrypt keys.1 (hybridChunks m₀ m₁ j.val i)
  let progs' : Fin k → Cslib.ProbComp CT :=
    fun i ↦ P.encrypt keys.1 (hybridChunks m₀ m₁ (j.val + 1) i)
  have hprogs'_j : progs' j = P.encrypt keys.1 (m₁ j) := by
    simp [progs', hybridChunks]
  have hoff : ∀ i : Fin k, i ≠ j → progs i = progs' i := by
    intro i hne
    have hval_ne : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
    dsimp only [progs, progs', hybridChunks]
    congr 1
    split_ifs <;> first | rfl | omega
  have hupd' := Cslib.ProbComp.eval_bind_pi_update progs' j
  rw [hprogs'_j] at hupd'
  have hstep :
      (Cslib.ProbComp.eval (P.encrypt keys.1 (m₁ j))).bind
        (fun c ↦ (Cslib.ProbComp.eval (Cslib.OracleComp.pi progs)).bind
          fun cts ↦ Cslib.ProbComp.eval (A keys.1 (Function.update cts j c))) =
      ((Cslib.ProbComp.eval (P.encrypt keys.1 (m₁ j))).bind
        (fun c ↦ (Cslib.ProbComp.eval (Cslib.OracleComp.pi progs)).map
          fun cts ↦ Function.update cts j c)).bind
        (fun cts ↦ Cslib.ProbComp.eval (A keys.1 cts)) := by
    rw [PMF.bind_bind]
    refine congrArg (PMF.bind (Cslib.ProbComp.eval (P.encrypt keys.1 (m₁ j)))) ?_
    funext c
    rw [PMF.bind_map]
    rfl
  have hswap :
      (Cslib.ProbComp.eval (P.encrypt keys.1 (m₁ j))).bind
        (fun c ↦ (Cslib.ProbComp.eval (Cslib.OracleComp.pi progs)).map
          fun cts ↦ Function.update cts j c) =
      (Cslib.ProbComp.eval (P.encrypt keys.1 (m₁ j))).bind
        (fun c ↦ (Cslib.ProbComp.eval (Cslib.OracleComp.pi progs')).map
          fun cts ↦ Function.update cts j c) := by
    refine congrArg (PMF.bind (Cslib.ProbComp.eval (P.encrypt keys.1 (m₁ j)))) ?_
    funext c
    exact map_update_pi_eq_of_eq_off progs progs' j c hoff
  change (Cslib.ProbComp.eval (P.encrypt keys.1 (m₁ j))).bind
      (fun c ↦ (Cslib.ProbComp.eval (Cslib.OracleComp.pi progs)).bind
        fun cts ↦ Cslib.ProbComp.eval (A keys.1 (Function.update cts j c))) =
    (Cslib.ProbComp.eval (Cslib.OracleComp.pi progs')).bind
      (fun cts ↦ Cslib.ProbComp.eval (A keys.1 cts))
  rw [hstep, hswap, hupd']

/-- **Multi-ciphertext hybrid reduction** (Section III.C & IV.A, `main.tex:349, 368, 436–445`):
an honest-but-curious server's advantage distinguishing two `k`-chunk encrypted queries is
bounded by the sum of `k` single-ciphertext `ExplicitCoinPKE.indCpaAdvantage` terms. -/
theorem serverViewAdvantage_le_sum_indCpaAdvantage {PK SK M R CT : Type}
    (P : Cslib.Crypto.Protocols.ExplicitCoinPKE PK SK M R CT) {k : ℕ}
    (m₀ m₁ : Fin k → M) (A : PK → (Fin k → CT) → Cslib.ProbComp Bool) :
    serverViewAdvantage P m₀ m₁ A ≤
      ∑ j : Fin k, P.indCpaAdvantage (m₀ j) (m₁ j) (hopAdversary P m₀ m₁ j A) := by
  let games : ℕ → Cslib.Crypto.Game := fun t ↦
    Cslib.ProbComp.eval (hybridServerGame P m₀ m₁ A t)
  have h0 : games 0 = Cslib.ProbComp.eval (serverViewGame P m₀ m₁ false A) := by
    simp [games, hybridServerGame, serverViewGame, hybridChunks_zero]
  have hk : games k = Cslib.ProbComp.eval (serverViewGame P m₀ m₁ true A) := by
    simp [games, hybridServerGame, serverViewGame, hybridChunks_self]
  have hhyb := Cslib.Crypto.Game.advantage_hybrid_le_sum games k
  rw [h0, hk] at hhyb
  refine le_trans hhyb ?_
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (games i).advantage (games (i + 1))) k]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  unfold Cslib.Crypto.Protocols.ExplicitCoinPKE.indCpaAdvantage
  dsimp only [games]
  rw [eval_indCpaGame_hopAdversary_false, eval_indCpaGame_hopAdversary_true]

/-- **Uniform `k`-ciphertext privacy bound** (`main.tex:349, 368, 443`): if every
single-ciphertext IND-CPA adversary has advantage at most `ε`, then the honest-but-curious
server's distinguishing advantage over `k` encrypted chunks is at most `k * ε`. -/
theorem serverViewAdvantage_le_mul_indCpaAdvantage {PK SK M R CT : Type}
    (P : Cslib.Crypto.Protocols.ExplicitCoinPKE PK SK M R CT) {k : ℕ}
    (m₀ m₁ : Fin k → M) (A : PK → (Fin k → CT) → Cslib.ProbComp Bool) {ε : ℝ≥0}
    (hCPA : ∀ (a b : M) (B : PK → CT → Cslib.ProbComp Bool), P.indCpaAdvantage a b B ≤ ε) :
    serverViewAdvantage P m₀ m₁ A ≤ k * ε := by
  calc
    serverViewAdvantage P m₀ m₁ A
      ≤ ∑ j : Fin k, P.indCpaAdvantage (m₀ j) (m₁ j) (hopAdversary P m₀ m₁ j A) :=
        serverViewAdvantage_le_sum_indCpaAdvantage P m₀ m₁ A
    _ ≤ ∑ _j : Fin k, ε := Finset.sum_le_sum fun j _ ↦ hCPA _ _ _
    _ = k * ε := by simp

/-- Client-side HE-HDC preprocessing: encode raw input `x ∈ ℝ^K` via the shared random
projection encoder `(B, b)`, partition the `D`-dimensional hypervector into
`numCiphertexts D (2 ^ r)` chunks of `2 ^ r` slots, and apply the CKKS plaintext encoder
`encodeChunk` to each chunk (`main.tex:210, 368, 436–445`). -/
noncomputable def heHdcClientChunks {D K : ℕ} {M : Type} (r : ℕ)
    (B : Matrix (Fin D) (Fin K) ℝ) (b : Fin D → ℝ)
    (encodeChunk : (Fin (2 ^ r) → ℝ) → M) (x : Fin K → ℝ) :
    Fin (numCiphertexts D (2 ^ r)) → M :=
  fun j ↦ encodeChunk (packChunk r (randomProjectionEncode B b x) j)

/-- **HE-HDC client-data confidentiality against an honest-but-curious server**
(Section III.C & IV.A, `main.tex:349, 368–375`): for any public encoder `(B, b)` and any two
private client inputs `x₀, x₁ ∈ ℝ^K`, if the underlying CKKS encryption scheme has
single-ciphertext IND-CPA advantage at most `ε`, then an honest-but-curious server's
distinguishing advantage is at most `numCiphertexts D (2 ^ r) * ε`. -/
theorem heHdc_client_privacy {D K : ℕ} {PK SK M R CT : Type}
    (P : Cslib.Crypto.Protocols.ExplicitCoinPKE PK SK M R CT) (r : ℕ)
    (B : Matrix (Fin D) (Fin K) ℝ) (b : Fin D → ℝ)
    (encodeChunk : (Fin (2 ^ r) → ℝ) → M)
    (x₀ x₁ : Fin K → ℝ)
    (A : PK → (Fin (numCiphertexts D (2 ^ r)) → CT) → Cslib.ProbComp Bool) {ε : ℝ≥0}
    (hCPA : ∀ (a b : M) (B' : PK → CT → Cslib.ProbComp Bool), P.indCpaAdvantage a b B' ≤ ε) :
    serverViewAdvantage P
        (heHdcClientChunks r B b encodeChunk x₀)
        (heHdcClientChunks r B b encodeChunk x₁) A ≤
      (numCiphertexts D (2 ^ r) : ℝ≥0) * ε :=
  serverViewAdvantage_le_mul_indCpaAdvantage P _ _ A hCPA

/-- **Case 1 HE-HDC client-data confidentiality** (`0 < D ≤ 2 ^ r`, `main.tex:438–440`): when
the entire query hypervector fits in one ciphertext (`k = 1`), the honest-but-curious server's
distinguishing advantage is bounded directly by `ε`. -/
theorem heHdc_client_privacy_case1 {D K : ℕ} {PK SK M R CT : Type}
    (P : Cslib.Crypto.Protocols.ExplicitCoinPKE PK SK M R CT) {r : ℕ}
    (hD : 0 < D) (hle : D ≤ 2 ^ r)
    (B : Matrix (Fin D) (Fin K) ℝ) (b : Fin D → ℝ)
    (encodeChunk : (Fin (2 ^ r) → ℝ) → M)
    (x₀ x₁ : Fin K → ℝ)
    (A : PK → (Fin (numCiphertexts D (2 ^ r)) → CT) → Cslib.ProbComp Bool) {ε : ℝ≥0}
    (hCPA : ∀ (a b : M) (B' : PK → CT → Cslib.ProbComp Bool), P.indCpaAdvantage a b B' ≤ ε) :
    serverViewAdvantage P
        (heHdcClientChunks r B b encodeChunk x₀)
        (heHdcClientChunks r B b encodeChunk x₁) A ≤ ε := by
  have h := heHdc_client_privacy P r B b encodeChunk x₀ x₁ A hCPA
  have hk : numCiphertexts D (2 ^ r) = 1 := numCiphertexts_eq_one_of_le hD hle
  calc
    serverViewAdvantage P
        (heHdcClientChunks r B b encodeChunk x₀)
        (heHdcClientChunks r B b encodeChunk x₁) A
      ≤ (numCiphertexts D (2 ^ r) : ℝ≥0) * ε := h
    _ = ε := by rw [hk, Nat.cast_one, one_mul]

end Papers.arxiv_2310_06840

end
