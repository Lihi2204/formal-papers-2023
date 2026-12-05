module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ertugrul Basar, "Kirchhoff Meets Johnson:
   In Pursuit of Unconditionally Secure Communication", arXiv:2312.02042 (v3),
   https://arxiv.org/abs/2312.02042, DOI: https://doi.org/10.1002/eng2.12958. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.BitVec
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Data.Int.GCD
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Classical Cryptography, Shamir's Three-Pass Protocol, and Physical-Layer Key Generation

Formalization under standard Lean axioms of the classical information-theoretic, algebraic,
and physical-layer (PHY) cryptographic protocols surveyed in Section IV (*In Pursuit of
Unconditionally Secure Communication*) and Figures 3–5 (`OTP.pdf`, `THREE_PASS.pdf`,
`Key_generation.pdf`) of Ertugrul Basar, *"Kirchhoff Meets Johnson: In Pursuit of Unconditionally
Secure Communication"*, `arXiv:2312.02042v3`.

## Main declarations

- **One-Time Pad & Shannon Perfect Secrecy**: `pmfProd`, `pmfProd_def`, `pmfProd_apply`,
  `otpEncrypt`, `otpEncrypt_def`, `otpEncrypt_involutive`, `otpEncrypt_bijective_right`,
  `otpEncrypt_bijective_left`, `otp_fig3_witness`, `otpJointPMF`, `otpJointPMF_def`,
  `otpJointPMF_apply`, `otp_ciphertext_marginal_uniform`, `otp_perfect_secrecy_prob`,
  `otp_perfect_secrecy_pmf_eq`, `otp_perfect_secrecy_entropy`,
  `shannon_perfect_secrecy_key_card_le`.
- **Shamir's Three-Pass Protocol & Diffie–Hellman–Merkle**: `ThreePassOperators`,
  `threePassStage1`, `threePassStage1_def`, `threePassStage2`, `threePassStage2_def`,
  `threePassStage3`, `threePassStage3_def`, `threePassDecrypt`, `threePassDecrypt_def`,
  `threePass_correct`, `modPowEquiv`, `modPowEquiv_apply`, `threePassModPow`,
  `threePassModPow_witness_23`, `diffieHellman_sharedKey`, `xorThreePass_eavesdropper_recovery`.
- **PHY Secret Key Generation & Artificial Noise Null-Space Beamforming**: `ReciprocalChannel`,
  `phyKeyAlice`, `phyKeyAlice_def`, `phyKeyBob`, `phyKeyBob_def`, `phyKey_agreement`,
  `phyKey_complex_witness`, `phyKey_real_witness`, `artificialNoise_nullspace_invariance`,
  `exists_nonzero_artificialNoise_of_finrank_lt`, `artificialNoise_mimo_witness`.

## Source correspondence

In Ertugrul Basar, *"Kirchhoff Meets Johnson: In Pursuit of Unconditionally Secure
Communication"*, `arXiv:2312.02042v3`:
- **Section IV.A (*Key Distribution Problem*) & Fig. 3 (`OTP.pdf`)**:
  - Vernam XOR encryption/decryption and 4-bit example ($M = 1110$, $K = 1010$, $C = 0100$):
    `otpEncrypt`, `otpEncrypt_def`, `otpEncrypt_involutive`, `otpEncrypt_bijective_right`,
    `otpEncrypt_bijective_left`, `otp_fig3_witness`.
  - Shannon's 1949 perfect secrecy ($P(M = m, C = c) = P(M = m) P(C = c)$, uniform ciphertext,
    $H(M \mid C) = H(M)$, $I(M; C) = 0$) and key-length theorem $|M| \le |K|$:
    `otpJointPMF`, `otpJointPMF_def`, `otpJointPMF_apply`, `otp_ciphertext_marginal_uniform`,
    `otp_perfect_secrecy_prob`, `otp_perfect_secrecy_pmf_eq`, `otp_perfect_secrecy_entropy`,
    `shannon_perfect_secrecy_key_card_le`.
- **Section IV.B (*Keyless Encryption and Practical Issues*) & Fig. 4 (`THREE_PASS.pdf`)**:
  - Three-pass double-padlock protocol and correctness:
    `ThreePassOperators`, `threePassStage1`, `threePassStage2`, `threePassStage3`,
    `threePassDecrypt`, `threePass_correct`.
  - Modular exponentiation instantiation modulo a prime $p$ and concrete prime witness ($p = 23$,
    $a = 5$, $b = 7$): `modPowEquiv`, `modPowEquiv_apply`, `threePassModPow`,
    `threePassModPow_witness_23`.
  - Diffie–Hellman–Merkle commutativity $(g^a)^b = (g^b)^a$: `diffieHellman_sharedKey`.
  - Eavesdropper recovery $c_1 \oplus c_2 \oplus c_3 = m$ against XOR three-pass padlocks:
    `xorThreePass_eavesdropper_recovery`.
- **Section IV.C (*Release the Kraken: Security at the PHY Level*) & Fig. 5
  (`Key_generation.pdf`)**:
  - Reciprocal two-way fading channel ($h_{ab} = h_{ba}$) and secret key agreement
    $K_a = s_a (s_b h_{ba}) = s_b (s_a h_{ab}) = K_b$, with complex and real fading witnesses:
    `ReciprocalChannel`, `phyKeyAlice`, `phyKeyBob`, `phyKey_agreement`,
    `phyKey_complex_witness`, `phyKey_real_witness`.
  - MIMO artificial noise null-space invariance $H(s + w) = H(s)$ for $w \in \ker H$, existence
    of nonzero null-space artificial noise when $\dim V_B < \dim V_A$, and $3 \times 2$ MIMO
    witness: `artificialNoise_nullspace_invariance`,
    `exists_nonzero_artificialNoise_of_finrank_lt`, `artificialNoise_mimo_witness`.
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2312_02042

section OneTimePad

/-- Independent product of two probability mass functions on $\alpha$ and $\beta$. -/
noncomputable def pmfProd {α β : Type*} (p : PMF α) (q : PMF β) : PMF (α × β) :=
  p.bind fun a ↦ q.map (Prod.mk a)

/-- Definitional unfolding of `pmfProd`. -/
lemma pmfProd_def {α β : Type*} (p : PMF α) (q : PMF β) :
    pmfProd p q = p.bind fun a ↦ q.map (Prod.mk a) := rfl

/-- Pointwise evaluation of `pmfProd p q` at `(a, b)` equals `p a * q b`. -/
@[simp, grind =]
lemma pmfProd_apply {α β : Type*} (p : PMF α) (q : PMF β) (a : α) (b : β) :
    pmfProd p q (a, b) = p a * q b := by
  classical
  rw [pmfProd_def, PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp
    · intro b' hb'; simp [hb'.symm]
  · intro a' ha'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun b' ↦ by simp [ha'.symm], mul_zero]

/-- Cartesian product notation `p ×ˢ q` for independent probability mass functions. -/
noncomputable scoped instance instSProdPMF {α β : Type*} :
    SProd (PMF α) (PMF β) (PMF (α × β)) where
  sprod := pmfProd

/-- Canonical finite type instance on `BitVec n` via `BitVec.equivFin`. -/
scoped instance instFintypeBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2 ^ n)) BitVec.equivFin.symm.toEquiv

/-- Canonical discrete measurable space on `BitVec n`. -/
scoped instance instMeasurableSpaceBitVec (n : ℕ) : MeasurableSpace (BitVec n) := ⊤

/-- One-time pad (Vernam cipher) encryption on $n$-bit vectors via bitwise XOR:
$\mathrm{otpEncrypt}(m, k) = m \oplus k$. -/
def otpEncrypt {n : ℕ} (plaintext key : BitVec n) : BitVec n :=
  plaintext ^^^ key

/-- Definitional unfolding of `otpEncrypt`. -/
lemma otpEncrypt_def {n : ℕ} (plaintext key : BitVec n) :
    otpEncrypt plaintext key = plaintext ^^^ key := rfl

/-- One-time pad encryption is involutive in its key argument: $(m \oplus k) \oplus k = m$. -/
@[simp, grind =]
theorem otpEncrypt_involutive {n : ℕ} (m k : BitVec n) :
    otpEncrypt (otpEncrypt m k) k = m := by
  simp only [otpEncrypt_def, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Fixing the key $k$, one-time pad encryption $m \mapsto m \oplus k$ is a bijection. -/
theorem otpEncrypt_bijective_right {n : ℕ} (k : BitVec n) :
    Function.Bijective (fun m : BitVec n ↦ otpEncrypt m k) :=
  Function.Involutive.bijective fun m ↦ otpEncrypt_involutive m k

/-- Fixing the plaintext $m$, one-time pad encryption $k \mapsto m \oplus k$ is a bijection. -/
theorem otpEncrypt_bijective_left {n : ℕ} (m : BitVec n) :
    Function.Bijective (fun k : BitVec n ↦ otpEncrypt m k) := by
  simpa only [otpEncrypt_def, BitVec.xor_comm m] using otpEncrypt_bijective_right m

/-- Concrete 4-bit one-time pad witness: for $M = 1110_2$ and $K = 1010_2$, encryption gives
$C = M \oplus K = 0100_2$ and decryption recovers $C \oplus K = 1110_2 = M$. -/
theorem otp_fig3_witness :
    let M : BitVec 4 := 0b1110#4
    let K : BitVec 4 := 0b1010#4
    let C : BitVec 4 := otpEncrypt M K
    C = 0b0100#4 ∧ otpEncrypt C K = M := by
  decide

/-- Joint probability mass function on $\mathrm{BitVec}\,n \times \mathrm{BitVec}\,n$ for an
arbitrary plaintext law `pM` and an independent uniform key `PMF.uniformFintype (BitVec n)`. -/
noncomputable def otpJointPMF {n : ℕ} (pM : PMF (BitVec n)) : PMF (BitVec n × BitVec n) :=
  pM ×ˢ PMF.uniformFintype (BitVec n)

/-- Definitional unfolding of `otpJointPMF`. -/
lemma otpJointPMF_def {n : ℕ} (pM : PMF (BitVec n)) :
    otpJointPMF pM = pM ×ˢ PMF.uniformFintype (BitVec n) := rfl

/-- Pointwise evaluation of `otpJointPMF pM` at `(m, k)`. -/
@[simp, grind =]
lemma otpJointPMF_apply {n : ℕ} (pM : PMF (BitVec n)) (m k : BitVec n) :
    otpJointPMF pM (m, k) = pM m * (Fintype.card (BitVec n) : ℝ≥0∞)⁻¹ := by
  rw [otpJointPMF_def]
  change pmfProd pM (PMF.uniformFintype (BitVec n)) (m, k) = _
  rw [pmfProd_apply, PMF.uniformFintype_apply]

private lemma otpEncrypt_eq_iff_key_eq {n : ℕ} (m k c : BitVec n) :
    otpEncrypt m k = c ↔ k = m ^^^ c := by
  constructor
  · rintro rfl
    simp [otpEncrypt_def, ← BitVec.xor_assoc]
  · rintro rfl
    simp [otpEncrypt_def, ← BitVec.xor_assoc]

/-- **Uniform ciphertext marginal of the one-time pad**: for any plaintext distribution `pM` on
$\mathrm{BitVec}\,n$ and independent uniform key, the induced ciphertext distribution is
uniform on $\mathrm{BitVec}\,n$. -/
theorem otp_ciphertext_marginal_uniform {n : ℕ} (pM : PMF (BitVec n)) :
    (otpJointPMF pM).map (fun p ↦ otpEncrypt p.1 p.2) = PMF.uniformFintype (BitVec n) := by
  classical
  ext c
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, PMF.uniformFintype_apply]
  have hrow : ∀ m : BitVec n,
      (∑ k : BitVec n, if c = otpEncrypt m k then otpJointPMF pM (m, k) else 0) =
        pM m * (Fintype.card (BitVec n) : ℝ≥0∞)⁻¹ := fun m ↦ by
    rw [Finset.sum_eq_single (m ^^^ c)]
    · have hmk : c = otpEncrypt m (m ^^^ c) := ((otpEncrypt_eq_iff_key_eq m (m ^^^ c) c).2 rfl).symm
      have hite : (if c = otpEncrypt m (m ^^^ c) then otpJointPMF pM (m, m ^^^ c) else 0) =
          otpJointPMF pM (m, m ^^^ c) := ite_eq_left hmk
      rw [hite, otpJointPMF_apply]
    · intro k _ hk
      have hne : c ≠ otpEncrypt m k := fun h ↦ hk ((otpEncrypt_eq_iff_key_eq m k c).1 h.symm)
      exact ite_eq_right hne
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hsum : (∑ x : BitVec n, ∑ y : BitVec n,
      if c = otpEncrypt x y then otpJointPMF pM (x, y) else 0) =
      ∑ m : BitVec n, pM m * (Fintype.card (BitVec n) : ℝ≥0∞)⁻¹ :=
    Finset.sum_congr rfl fun m _ ↦ by convert hrow m
  trans (∑ m : BitVec n, pM m * (Fintype.card (BitVec n) : ℝ≥0∞)⁻¹)
  · convert hsum
  · have htot : ∑ m : BitVec n, pM m = 1 := (tsum_fintype fun m ↦ pM m).symm.trans pM.tsum_coe
    rw [← Finset.sum_mul, htot, one_mul]

/-- **Probabilistic perfect secrecy of the one-time pad**: for any plaintext law `pM`, plaintext
$m$, and ciphertext $c$, the joint event $\{M = m \land M \oplus K = c\}$ has probability
$P(M = m) \cdot P(C = c)$. -/
theorem otp_perfect_secrecy_prob {n : ℕ} (pM : PMF (BitVec n)) (m c : BitVec n) :
    (otpJointPMF pM).toMeasure.real {p | p.1 = m ∧ otpEncrypt p.1 p.2 = c} =
      (pM m).toReal * ((PMF.uniformFintype (BitVec n)) c).toReal := by
  have hset : {p : BitVec n × BitVec n | p.1 = m ∧ otpEncrypt p.1 p.2 = c} = {(m, m ^^^ c)} := by
    ext ⟨m', k'⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq,
      otpEncrypt_eq_iff_key_eq]
    exact ⟨fun ⟨hm, hk⟩ ↦ ⟨hm, hm ▸ hk⟩, fun ⟨hm, hk⟩ ↦ ⟨hm, hm ▸ hk⟩⟩
  rw [hset, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    otpJointPMF_apply, PMF.uniformFintype_apply, ENNReal.toReal_mul]

/-- **PMF product factorization of one-time pad encryption**: for any plaintext distribution `pM`
on `BitVec n`, the joint law of `(M, M ⊕ K)` under `otpJointPMF pM` equals the independent
product of `pM` and the ciphertext marginal. -/
theorem otp_perfect_secrecy_pmf_eq {n : ℕ} (pM : PMF (BitVec n)) :
    (otpJointPMF pM).map (fun p ↦ (p.1, otpEncrypt p.1 p.2)) =
      pM ×ˢ ((otpJointPMF pM).map (fun p ↦ otpEncrypt p.1 p.2)) := by
  classical
  rw [otp_ciphertext_marginal_uniform]
  ext ⟨m, c⟩
  change ((otpJointPMF pM).map (fun p ↦ (p.1, otpEncrypt p.1 p.2))) (m, c) =
    pmfProd pM (PMF.uniformFintype (BitVec n)) (m, c)
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, pmfProd_apply, PMF.uniformFintype_apply,
    Finset.sum_eq_single m]
  · rw [Finset.sum_eq_single (m ^^^ c)]
    · have hpair : (m, c) = (m, otpEncrypt m (m ^^^ c)) :=
        Prod.ext rfl ((otpEncrypt_eq_iff_key_eq m (m ^^^ c) c).2 rfl).symm
      have hite : (if (m, c) = (m, otpEncrypt m (m ^^^ c)) then
          otpJointPMF pM (m, m ^^^ c) else 0) = otpJointPMF pM (m, m ^^^ c) :=
        ite_eq_left hpair
      trans otpJointPMF pM (m, m ^^^ c)
      · convert hite
      · exact otpJointPMF_apply pM m (m ^^^ c)
    · intro k _ hk
      exact ite_eq_right fun hpair ↦ hk ((otpEncrypt_eq_iff_key_eq m k c).1
        (congrArg Prod.snd hpair).symm)
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro m' _ hm'
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun hpair ↦ hm' (congrArg Prod.fst hpair).symm
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Entropic perfect secrecy of the one-time pad**: under `otpJointPMF pM`, conditioning the
plaintext $M$ on the ciphertext $C = M \oplus K$ preserves Shannon entropy
($H(M \mid C) = H(M)$), and the mutual information $I(M; C)$ vanishes in both `ℝ≥0∞` and `ℝ`. -/
theorem otp_perfect_secrecy_entropy {n : ℕ} (pM : PMF (BitVec n)) :
    InformationTheory.condEntropyRVReal Prod.fst (fun p ↦ otpEncrypt p.1 p.2)
        (otpJointPMF pM).toMeasure =
      InformationTheory.shannonEntropyRVReal Prod.fst (otpJointPMF pM).toMeasure ∧
    InformationTheory.mutualInfoRV Prod.fst (fun p ↦ otpEncrypt p.1 p.2)
        (otpJointPMF pM).toMeasure = 0 ∧
    (InformationTheory.mutualInfoRV Prod.fst (fun p ↦ otpEncrypt p.1 p.2)
        (otpJointPMF pM).toMeasure).toReal = 0 := by
  set P : Measure (BitVec n × BitVec n) := (otpJointPMF pM).toMeasure
  set M : BitVec n × BitVec n → BitVec n := Prod.fst
  set C : BitVec n × BitVec n → BitVec n := fun p ↦ otpEncrypt p.1 p.2
  have hM : Measurable M := Measurable.of_discrete
  have hC : Measurable C := Measurable.of_discrete
  have hjoint : P.map (fun p ↦ (M p, C p)) = (P.map M).prod (P.map C) := by
    have h1 : P.map (fun p ↦ (M p, C p)) =
        ((otpJointPMF pM).map (fun p ↦ (M p, C p))).toMeasure :=
      PMF.toMeasure_map _ _ (hM.prodMk hC)
    have h2 : P.map M = pM.toMeasure := by
      rw [PMF.toMeasure_map _ _ hM]
      congr 1
      ext m
      classical
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single m]
      · simp only [M, ↓reduceIte, otpJointPMF_apply, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        rw [mul_left_comm,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
            (ENNReal.natCast_ne_top _), mul_one]
      · intro m' _ hm'
        refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right (Ne.symm hm')
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have h3 : P.map C = (PMF.uniformFintype (BitVec n)).toMeasure := by
      rw [PMF.toMeasure_map _ _ hC, otp_ciphertext_marginal_uniform]
    rw [h1, h2, h3]
    have hpmf : ((otpJointPMF pM).map (fun p ↦ (M p, C p))).toMeasure.toPMF =
        (pM.toMeasure.prod (PMF.uniformFintype (BitVec n)).toMeasure).toPMF := by
      ext ⟨m, c⟩
      rw [Measure.toPMF_apply, Measure.toPMF_apply, ← h1, ← h2, ← h3]
      have hreal : (P.map (fun p ↦ (M p, C p))).real {(m, c)} =
          ((P.map M).prod (P.map C)).real {(m, c)} := by
        rw [Measure.real, Measure.map_apply (hM.prodMk hC) (measurableSet_singleton _),
          ← Measure.real,
          show (fun p ↦ (M p, C p)) ⁻¹' ({(m, c)} : Set (BitVec n × BitVec n)) =
            {p | p.1 = m ∧ otpEncrypt p.1 p.2 = c} by
              ext p; simp [M, C, Prod.ext_iff],
          otp_perfect_secrecy_prob, ← Set.singleton_prod_singleton, measureReal_prod_prod,
          h2, h3, Measure.real, Measure.real,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hreal
    have hmeas := congrArg PMF.toMeasure hpmf
    rwa [Measure.toPMF_toMeasure, Measure.toPMF_toMeasure] at hmeas
  have hindep : M ⟂ᵢ[P] C :=
    (indepFun_iff_map_prod_eq_prod_map_map hM.aemeasurable hC.aemeasurable).2 hjoint
  have hmi0 : InformationTheory.mutualInfoRV M C P = 0 :=
    (InformationTheory.mutualInfoRV_eq_zero_iff_indepFun hM.aemeasurable hC.aemeasurable).2 hindep
  have hmi_real : (InformationTheory.mutualInfoRV M C P).toReal = 0 := by
    rw [hmi0, ENNReal.toReal_zero]
  have hcond : InformationTheory.condEntropyRVReal M C P =
      InformationTheory.shannonEntropyRVReal M P := by
    linarith [InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := P)
      hM.aemeasurable hC.aemeasurable]
  exact ⟨hcond, hmi0, hmi_real⟩

/-- **Shannon's 1949 key-cardinality theorem**: for finite plaintext and key alphabets $M, K$,
ciphertext alphabet $C$, encryption/decryption maps $E : M \to K \to C$ and $D : C \to K \to M$
with $D(E(m, k), k) = m$, full-support plaintext distribution $p_M$, and key distribution $p_K$
achieving perfect secrecy $(M, E(M, K)) \sim p_M \times p_C$, we must have $|M| \le |K|$. -/
theorem shannon_perfect_secrecy_key_card_le {M K C : Type*}
    [Fintype M] [Fintype K]
    (E : M → K → C) (D : C → K → M) (hdec : ∀ m k, D (E m k) k = m)
    (pM : PMF M) (hpM : ∀ m, pM m ≠ 0) (pK : PMF K)
    (hsec : (pM ×ˢ pK).map (fun p ↦ (p.1, E p.1 p.2)) =
      pM ×ˢ ((pM ×ˢ pK).map (fun p ↦ E p.1 p.2))) :
    Fintype.card M ≤ Fintype.card K := by
  classical
  rcases isEmpty_or_nonempty M with hM_empty | ⟨⟨m₀⟩⟩
  · simp [Fintype.card_eq_zero]
  · obtain ⟨k₀, hk₀⟩ := pK.support_nonempty
    have hk₀_ne : pK k₀ ≠ 0 := (pK.mem_support_iff k₀).1 hk₀
    set c₀ : C := E m₀ k₀
    set pC : PMF C := (pM ×ˢ pK).map (fun p ↦ E p.1 p.2)
    have hpC_pos : pC c₀ ≠ 0 := by
      intro h0
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero_iff] at h0
      have hterm := h0 (m₀, k₀) (Finset.mem_univ _)
      rw [ite_eq_left (rfl : c₀ = E m₀ k₀)] at hterm
      change pmfProd pM pK (m₀, k₀) = 0 at hterm
      rw [pmfProd_apply, mul_eq_zero] at hterm
      exact hterm.elim (hpM m₀) hk₀_ne
    have hex : ∀ m : M, ∃ k : K, E m k = c₀ := fun m ↦ by
      have hpt := DFunLike.congr_fun hsec (m, c₀)
      change ((pM ×ˢ pK).map (fun p ↦ (p.1, E p.1 p.2))) (m, c₀) = pmfProd pM pC (m, c₀) at hpt
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, pmfProd_apply] at hpt
      have hpt' : (∑ m' : M, ∑ k : K,
          if (m, c₀) = (m', E m' k) then (pM ×ˢ pK) (m', k) else 0) = pM m * pC c₀ := by
        convert hpt
      have hrow : (∑ m' : M, ∑ k : K,
          if (m, c₀) = (m', E m' k) then (pM ×ˢ pK) (m', k) else 0) =
          pM m * ∑ k : K, if E m k = c₀ then pK k else 0 := by
        rw [Finset.sum_eq_single m]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          change (if (m, c₀) = (m, E m k) then pmfProd pM pK (m, k) else 0) = _
          rw [pmfProd_apply]
          by_cases hk : E m k = c₀
          · simp [hk]
          · simp [hk, Ne.symm hk]
        · intro m' _ hm'
          refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun heq ↦
            hm' (congrArg Prod.fst heq).symm
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hrow] at hpt'
      have hsum_eq : (∑ k : K, if E m k = c₀ then pK k else 0) = pC c₀ :=
        (ENNReal.mul_right_inj (hpM m) (pM.apply_ne_top m)).1 hpt'
      by_contra hnone
      push Not at hnone
      have hzero : (∑ k : K, if E m k = c₀ then pK k else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ ite_eq_right (hnone k)
      exact hpC_pos (hsum_eq.symm.trans hzero)
    let f : M → K := fun m ↦ Classical.choose (hex m)
    have hf_spec : ∀ m : M, E m (f m) = c₀ := fun m ↦ Classical.choose_spec (hex m)
    have hf_inj : Function.Injective f := fun m₁ m₂ hfm ↦ by
      calc
        m₁ = D (E m₁ (f m₁)) (f m₁) := (hdec m₁ (f m₁)).symm
        _ = D c₀ (f m₁) := by rw [hf_spec m₁]
        _ = D c₀ (f m₂) := by rw [hfm]
        _ = D (E m₂ (f m₂)) (f m₂) := by rw [hf_spec m₂]
        _ = m₂ := hdec m₂ (f m₂)
    exact Fintype.card_le_of_injective f hf_inj

end OneTimePad

section ThreePassAndDHM

/-- Commuting locking/unlocking equivalences $(A, B)$ on a message space $X$ for Shamir's
three-pass (no-key) protocol. -/
@[ext]
structure ThreePassOperators (X : Type*) where
  /-- Alice's locking/unlocking bijection $A : X \simeq X$. -/
  lockA : X ≃ X
  /-- Bob's locking/unlocking bijection $B : X \simeq X$. -/
  lockB : X ≃ X
  /-- Commutativity of Alice's and Bob's locking maps: $A(B(x)) = B(A(x))$. -/
  comm : ∀ x : X, lockA (lockB x) = lockB (lockA x)

/-- Stage 1 of Shamir's three-pass protocol: Alice locks message $m$ with $A$. -/
def threePassStage1 {X : Type*} (ops : ThreePassOperators X) (m : X) : X :=
  ops.lockA m

/-- Definitional unfolding of `threePassStage1`. -/
lemma threePassStage1_def {X : Type*} (ops : ThreePassOperators X) (m : X) :
    threePassStage1 ops m = ops.lockA m := rfl

/-- Stage 2 of Shamir's three-pass protocol: Bob locks $c_1$ with $B$. -/
def threePassStage2 {X : Type*} (ops : ThreePassOperators X) (c₁ : X) : X :=
  ops.lockB c₁

/-- Definitional unfolding of `threePassStage2`. -/
lemma threePassStage2_def {X : Type*} (ops : ThreePassOperators X) (c₁ : X) :
    threePassStage2 ops c₁ = ops.lockB c₁ := rfl

/-- Stage 3 of Shamir's three-pass protocol: Alice removes her lock $A^{-1}$ from $c_2$. -/
def threePassStage3 {X : Type*} (ops : ThreePassOperators X) (c₂ : X) : X :=
  ops.lockA.symm c₂

/-- Definitional unfolding of `threePassStage3`. -/
lemma threePassStage3_def {X : Type*} (ops : ThreePassOperators X) (c₂ : X) :
    threePassStage3 ops c₂ = ops.lockA.symm c₂ := rfl

/-- Final decryption of Shamir's three-pass protocol: Bob removes his lock $B^{-1}$ from $c_3$. -/
def threePassDecrypt {X : Type*} (ops : ThreePassOperators X) (c₃ : X) : X :=
  ops.lockB.symm c₃

/-- Definitional unfolding of `threePassDecrypt`. -/
lemma threePassDecrypt_def {X : Type*} (ops : ThreePassOperators X) (c₃ : X) :
    threePassDecrypt ops c₃ = ops.lockB.symm c₃ := rfl

/-- **Correctness of Shamir's three-pass protocol**: for any commuting locking equivalences
`ops : ThreePassOperators X` and message `m : X`, Bob's decryption recovers `m`. -/
theorem threePass_correct {X : Type*} (ops : ThreePassOperators X) (m : X) :
    threePassDecrypt ops
        (threePassStage3 ops (threePassStage2 ops (threePassStage1 ops m))) = m := by
  simp only [threePassStage1_def, threePassStage2_def, threePassStage3_def, threePassDecrypt_def,
    ← ops.comm, Equiv.symm_apply_apply]

/-- Modular exponentiation $x \mapsto x^a$ on $(\mathbb{Z}/p\mathbb{Z})^\times$ as an equivalence
whenever $p$ is prime and $\gcd(a, p - 1) = 1$, inverted via Fermat's Little Theorem and
Bézout's identity. -/
def modPowEquiv (p a : ℕ) [Fact p.Prime] (ha : Nat.Coprime a (p - 1)) :
    (ZMod p)ˣ ≃ (ZMod p)ˣ where
  toFun x := x ^ a
  invFun y := y ^ Nat.gcdA a (p - 1)
  left_inv x := by
    have hflt : (x : (ZMod p)ˣ) ^ ((p - 1 : ℕ) : ℤ) = 1 := by
      rw [zpow_natCast, ZMod.units_pow_card_sub_one_eq_one]
    have hbez : (a : ℤ) * Nat.gcdA a (p - 1) =
        1 - ((p - 1 : ℕ) : ℤ) * Nat.gcdB a (p - 1) := by
      have h := Nat.gcd_eq_gcd_ab a (p - 1)
      rw [ha, Nat.cast_one] at h
      linarith
    calc
      (x ^ a) ^ Nat.gcdA a (p - 1)
          = x ^ ((a : ℤ) * Nat.gcdA a (p - 1)) := by rw [← zpow_natCast, ← zpow_mul]
      _ = x ^ (1 - ((p - 1 : ℕ) : ℤ) * Nat.gcdB a (p - 1)) := by rw [hbez]
      _ = x ^ (1 : ℤ) / x ^ (((p - 1 : ℕ) : ℤ) * Nat.gcdB a (p - 1)) := zpow_sub x _ _
      _ = x / (x ^ ((p - 1 : ℕ) : ℤ)) ^ Nat.gcdB a (p - 1) := by rw [zpow_one, zpow_mul]
      _ = x := by rw [hflt, one_zpow, div_one]
  right_inv y := by
    have hflt : (y : (ZMod p)ˣ) ^ ((p - 1 : ℕ) : ℤ) = 1 := by
      rw [zpow_natCast, ZMod.units_pow_card_sub_one_eq_one]
    have hbez : Nat.gcdA a (p - 1) * (a : ℤ) =
        1 - ((p - 1 : ℕ) : ℤ) * Nat.gcdB a (p - 1) := by
      have h := Nat.gcd_eq_gcd_ab a (p - 1)
      rw [ha, Nat.cast_one] at h
      linarith
    calc
      (y ^ Nat.gcdA a (p - 1)) ^ a
          = y ^ (Nat.gcdA a (p - 1) * (a : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
      _ = y ^ (1 - ((p - 1 : ℕ) : ℤ) * Nat.gcdB a (p - 1)) := by rw [hbez]
      _ = y ^ (1 : ℤ) / y ^ (((p - 1 : ℕ) : ℤ) * Nat.gcdB a (p - 1)) := zpow_sub y _ _
      _ = y / (y ^ ((p - 1 : ℕ) : ℤ)) ^ Nat.gcdB a (p - 1) := by rw [zpow_one, zpow_mul]
      _ = y := by rw [hflt, one_zpow, div_one]

/-- Evaluation of `modPowEquiv` is modular exponentiation $x \mapsto x^a$. -/
@[simp, grind =]
lemma modPowEquiv_apply (p a : ℕ) [Fact p.Prime] (ha : Nat.Coprime a (p - 1)) (x : (ZMod p)ˣ) :
    modPowEquiv p a ha x = x ^ a := rfl

/-- Concrete Shamir three-pass operators on $(\mathbb{Z}/p\mathbb{Z})^\times$ using modular
exponentiation by $a$ and $b$ coprime to $p - 1$. -/
def threePassModPow (p a b : ℕ) [Fact p.Prime]
    (ha : Nat.Coprime a (p - 1)) (hb : Nat.Coprime b (p - 1)) :
    ThreePassOperators (ZMod p)ˣ where
  lockA := modPowEquiv p a ha
  lockB := modPowEquiv p b hb
  comm x := by
    simp only [modPowEquiv_apply, ← pow_mul, mul_comm a b]

/-- Concrete prime witness for Shamir's modular-exponentiation three-pass protocol with $p = 23$,
$a = 5$, $b = 7$, and message $m = 6 \in (\mathbb{Z}/23\mathbb{Z})^\times$. -/
theorem threePassModPow_witness_23 :
    have : Fact (Nat.Prime 23) := ⟨by decide⟩
    have ha : Nat.Coprime 5 (23 - 1) := by decide
    have hb : Nat.Coprime 7 (23 - 1) := by decide
    let ops := threePassModPow 23 5 7 ha hb
    let m : (ZMod 23)ˣ := ZMod.unitOfCoprime 6 (by decide)
    threePassStage1 ops m = ZMod.unitOfCoprime 2 (by decide) ∧
      threePassStage2 ops (threePassStage1 ops m) = ZMod.unitOfCoprime 13 (by decide) ∧
      threePassStage3 ops (threePassStage2 ops (threePassStage1 ops m)) =
        ZMod.unitOfCoprime 3 (by decide) ∧
      threePassDecrypt ops
        (threePassStage3 ops (threePassStage2 ops (threePassStage1 ops m))) = m := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  have ha : Nat.Coprime 5 (23 - 1) := by decide
  have hb : Nat.Coprime 7 (23 - 1) := by decide
  let ops := threePassModPow 23 5 7 ha hb
  let m : (ZMod 23)ˣ := ZMod.unitOfCoprime 6 (by decide)
  have h1 : threePassStage1 ops m = ZMod.unitOfCoprime 2 (by decide) := by
    ext
    dsimp only [ops, m]
    rfl
  have h2 : threePassStage2 ops (threePassStage1 ops m) =
      ZMod.unitOfCoprime 13 (by decide) := by
    rw [h1]
    ext
    rfl
  have h4 : threePassDecrypt ops
      (threePassStage3 ops (threePassStage2 ops (threePassStage1 ops m))) = m :=
    threePass_correct ops m
  have h3 : threePassStage3 ops (threePassStage2 ops (threePassStage1 ops m)) =
      ZMod.unitOfCoprime 3 (by decide) := by
    have hdec : ops.lockB.symm
        (threePassStage3 ops (threePassStage2 ops (threePassStage1 ops m))) = m := h4
    calc
      threePassStage3 ops (threePassStage2 ops (threePassStage1 ops m))
          = ops.lockB (ops.lockB.symm
              (threePassStage3 ops (threePassStage2 ops (threePassStage1 ops m)))) :=
            (Equiv.apply_symm_apply ops.lockB _).symm
      _ = ops.lockB m := by rw [hdec]
      _ = ZMod.unitOfCoprime 3 (by decide) := by
            ext
            dsimp only [ops, m]
            rfl
  exact ⟨h1, h2, h3, h4⟩

/-- **Diffie–Hellman–Merkle shared key agreement** in any commutative monoid $M$:
$(g^a)^b = (g^b)^a$ for any base $g \in M$ and exponents $a, b \in \mathbb{N}$. -/
theorem diffieHellman_sharedKey {M : Type*} [CommMonoid M] (g : M) (a b : ℕ) :
    (g ^ a) ^ b = (g ^ b) ^ a := by
  rw [← pow_mul, mul_comm, pow_mul]

/-- **Eavesdropper recovery against XOR three-pass padlocks**: if Alice and Bob use bitwise XOR
locks $A(m) = m \oplus k_A$ and $B(m) = m \oplus k_B$ on $n$-bit vectors, an eavesdropper
observing the three public messages $(c_1, c_2, c_3) =
(m \oplus k_A,\, (m \oplus k_A) \oplus k_B,\, ((m \oplus k_A) \oplus k_B) \oplus k_A)$ recovers
$c_1 \oplus c_2 \oplus c_3 = m$. -/
theorem xorThreePass_eavesdropper_recovery {n : ℕ} (m kA kB : BitVec n) :
    let c₁ := m ^^^ kA
    let c₂ := (m ^^^ kA) ^^^ kB
    let c₃ := ((m ^^^ kA) ^^^ kB) ^^^ kA
    c₁ ^^^ c₂ ^^^ c₃ = m := by
  dsimp only
  have hc3 : ((m ^^^ kA) ^^^ kB) ^^^ kA = m ^^^ kB := by
    rw [BitVec.xor_assoc (m ^^^ kA) kB kA, BitVec.xor_comm kB kA,
      ← BitVec.xor_assoc (m ^^^ kA) kA kB, BitVec.xor_assoc m kA kA, BitVec.xor_self,
      BitVec.xor_zero]
  have hc12 : (m ^^^ kA) ^^^ ((m ^^^ kA) ^^^ kB) = kB := by
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  rw [hc3, hc12, BitVec.xor_comm kB (m ^^^ kB), BitVec.xor_assoc, BitVec.xor_self,
    BitVec.xor_zero]

end ThreePassAndDHM

section PhysicalLayerKeyGen

/-- Reciprocal two-way channel between Alice and Bob over a commutative ring $R$, encoding
forward and reverse channel gains $h_{ab} = h_{ba}$. -/
@[ext]
structure ReciprocalChannel (R : Type*) [CommRing R] where
  /-- Forward channel gain $h_{ab}$ from Alice to Bob. -/
  gainAB : R
  /-- Reverse channel gain $h_{ba}$ from Bob to Alice. -/
  gainBA : R
  /-- Channel reciprocity condition $h_{ab} = h_{ba}$. -/
  reciprocity : gainAB = gainBA

/-- Secret key $K_a = s_a (s_b h_{ba})$ formed by Alice from her local random signal $s_a$ and
Bob's received pilot $s_b h_{ba}$. -/
def phyKeyAlice {R : Type*} [CommRing R] (ch : ReciprocalChannel R) (sA sB : R) : R :=
  sA * (sB * ch.gainBA)

/-- Definitional unfolding of `phyKeyAlice`. -/
lemma phyKeyAlice_def {R : Type*} [CommRing R] (ch : ReciprocalChannel R) (sA sB : R) :
    phyKeyAlice ch sA sB = sA * (sB * ch.gainBA) := rfl

/-- Secret key $K_b = s_b (s_a h_{ab})$ formed by Bob from his local random signal $s_b$ and
Alice's received pilot $s_a h_{ab}$. -/
def phyKeyBob {R : Type*} [CommRing R] (ch : ReciprocalChannel R) (sA sB : R) : R :=
  sB * (sA * ch.gainAB)

/-- Definitional unfolding of `phyKeyBob`. -/
lemma phyKeyBob_def {R : Type*} [CommRing R] (ch : ReciprocalChannel R) (sA sB : R) :
    phyKeyBob ch sA sB = sB * (sA * ch.gainAB) := rfl

/-- **Physical-layer secret key agreement**: under channel reciprocity $h_{ab} = h_{ba}$, Alice
and Bob derive identical keys $K_a = s_a (s_b h_{ba}) = s_b (s_a h_{ab}) = K_b$. -/
theorem phyKey_agreement {R : Type*} [CommRing R] (ch : ReciprocalChannel R) (sA sB : R) :
    phyKeyAlice ch sA sB = phyKeyBob ch sA sB := by
  rw [phyKeyAlice_def, phyKeyBob_def, ch.reciprocity, mul_left_comm]

/-- Concrete complex baseband fading witness for physical-layer secret key agreement over
$\mathbb{C}$. -/
theorem phyKey_complex_witness :
    let h : ℂ := ⟨3, 4⟩
    let ch : ReciprocalChannel ℂ := ⟨h, h, rfl⟩
    let sA : ℂ := ⟨1, -2⟩
    let sB : ℂ := ⟨-2, 5⟩
    phyKeyAlice ch sA sB = phyKeyBob ch sA sB ∧
      phyKeyAlice ch sA sB = ⟨-12, 59⟩ := by
  refine ⟨phyKey_agreement _ _ _, ?_⟩
  rw [Complex.ext_iff]
  constructor <;> simp [phyKeyAlice_def] <;> norm_num

/-- Concrete real flat-fading witness for physical-layer secret key agreement over $\mathbb{R}$. -/
theorem phyKey_real_witness :
    let ch : ReciprocalChannel ℝ := ⟨3 / 2, 3 / 2, rfl⟩
    phyKeyAlice ch (5 / 4) (-7 / 8) = phyKeyBob ch (5 / 4) (-7 / 8) ∧
      phyKeyAlice ch (5 / 4) (-7 / 8) = -105 / 64 := by
  refine ⟨phyKey_agreement _ _ _, ?_⟩
  norm_num [phyKeyAlice_def]

/-- **Null-space invariance of artificial noise beamforming**: if the artificial noise vector
$w$ belongs to $\ker H$ for a linear MIMO channel $H : V_A \to_R V_B$, then adding $w$ to the
information-bearing signal $s$ leaves Bob's received signal unchanged: $H(s + w) = H(s)$. -/
theorem artificialNoise_nullspace_invariance {R VA VB : Type*} [Semiring R]
    [AddCommMonoid VA] [AddCommMonoid VB] [Module R VA] [Module R VB]
    (H : VA →ₗ[R] VB) (s w : VA) (hw : w ∈ LinearMap.ker H) :
    H (s + w) = H s := by
  rw [map_add, LinearMap.mem_ker.mp hw, add_zero]

/-- **Existence of nonzero null-space artificial noise**: whenever Alice has strictly more
antennas than Bob ($\dim_K V_B < \dim_K V_A$) over a field $K$, any linear MIMO channel
$H : V_A \to_K V_B$ admits a nonzero artificial noise vector $w \in \ker H$. -/
theorem exists_nonzero_artificialNoise_of_finrank_lt {K VA VB : Type*} [Field K]
    [AddCommGroup VA] [Module K VA] [AddCommGroup VB] [Module K VB]
    [FiniteDimensional K VA] [FiniteDimensional K VB]
    (H : VA →ₗ[K] VB) (hdim : Module.finrank K VB < Module.finrank K VA) :
    ∃ w : VA, w ≠ 0 ∧ H w = 0 := by
  have hrange : Module.finrank K (LinearMap.range H) ≤ Module.finrank K VB :=
    Submodule.finrank_le (LinearMap.range H)
  have hrn : Module.finrank K (LinearMap.range H) + Module.finrank K (LinearMap.ker H) =
      Module.finrank K VA :=
    LinearMap.finrank_range_add_finrank_ker H
  have hker_pos : 0 < Module.finrank K (LinearMap.ker H) := by omega
  have hker_ne_bot : LinearMap.ker H ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨w, hw_ker, hw_ne⟩ := (Submodule.ne_bot_iff (LinearMap.ker H)).mp hker_ne_bot
  exact ⟨w, hw_ne, LinearMap.mem_ker.mp hw_ker⟩

/-- Concrete $3 \times 2$ real MIMO witness for artificial noise null-space beamforming:
for $H(x_0, x_1, x_2) = (x_0 + x_2,\, x_1 - x_2)$, $w = (-1, 1, 1) \ne 0$ satisfies $H(w) = 0$
and $H(s + w) = H(s)$ for all $s \in \mathbb{R}^3$. -/
theorem artificialNoise_mimo_witness :
    let H : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun x i ↦ if i = 0 then x 0 + x 2 else x 1 - x 2
        map_add' := fun x y ↦ by
          ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c x ↦ by
          ext i; fin_cases i <;> simp <;> ring }
    let w : Fin 3 → ℝ := ![(-1 : ℝ), 1, 1]
    w ≠ 0 ∧ H w = 0 ∧ ∀ s : Fin 3 → ℝ, H (s + w) = H s := by
  refine ⟨fun h0 ↦ by simpa using congrFun h0 1, ?_, fun s ↦ ?_⟩
  · ext i; fin_cases i <;> simp
  · exact artificialNoise_nullspace_invariance _ s _ (by
      rw [LinearMap.mem_ker]; ext i; fin_cases i <;> simp)

end PhysicalLayerKeyGen

end Papers.arxiv_2312_02042

end
