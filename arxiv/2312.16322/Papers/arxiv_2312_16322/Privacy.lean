module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikas Srivastava, Paresh Baidya, Sihem
   Mesnager, Debasish Roy, Sumit Kumar Debnath, "Blockchain-Envisioned Post-Quantum Secure
   Sanitizable Signature for Audit Logs Management", arXiv:2312.16322,
   https://arxiv.org/abs/2312.16322. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16322.MulSAN
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind

/-!
# Privacy of `Mul-SAN` (Theorem 2) and Formalization-Note Witnesses

This module proves **Theorem 2 (`main.tex:391-395`)** of `arXiv:2312.16322`: `Mul-SAN` provides
privacy (in fact, perfect information-theoretic privacy: the `LoRSanit` oracle output distribution
is identical for challenge bits `b = false` and `b = true`, so every adversary — PPT or unbounded —
has guessing advantage identically `0`).

It also provides two compiling witnesses documented in `Papers/arxiv_2312_16322/README.md`
(`## Formalization Notes`):

* `not_negligible_privacyGame_succProbability`: under the literal wording of Definition 4
  (`main.tex:244-246`, "success probability ... is negligible" rather than the indistinguishability
  advantage `|Pr[EXP-Privacy = 1] - 1/2|` used in the proof of Theorem 2 at `main.tex:394`), the
  trivial constant-`false` PPT adversary wins with probability `1 / 2` for every sanitizable
  signature scheme, which is not negligible.
* `mvSanitize_fails_of_fixed_ne`: under the literal `≠` typo at `main.tex:284`
  (`FIXED_AD(msg') ≠ FIXED_AD(msg)` for admissible modifications), any collision-free hash
  causes the untouched fixed-part signature `σ₁` to fail verification on the modified message
  `msg'`.

## Main results

* `Papers.arxiv_2312_16322.eval_lorSanitOracle_mulSANPair_eq`
* `Papers.arxiv_2312_16322.guessingAdvantage_privacyGame_mulSANPair_eq_zero`
* `Papers.arxiv_2312_16322.theorem_2_mulSANPair_privacy`
* `Papers.arxiv_2312_16322.theorem_2_mulSAN_privacy`
* `Papers.arxiv_2312_16322.not_negligible_privacyGame_succProbability`
* `Papers.arxiv_2312_16322.mvSanitize_fails_of_fixed_ne`
-/

public section

namespace Papers.arxiv_2312_16322

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM SanitizableSignatureScheme
open scoped NNReal

/-! ### Theorem 2: Perfect and Computational Privacy of `Mul-SAN` (`main.tex:391-395`) -/

/-- **Identical `LoRSanit` oracle distributions (`main.tex:394`)**: for any supported signer and
sanitizer key pairs of `mulSANPair S_sign S_sanit A`, the `LoRSanit` oracle has the exact same
output distribution for `b = false` and `b = true` on every query word `w`. -/
theorem eval_lorSanitOracle_mulSANPair_eq
    (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem) (n : ℕ)
    {pkSign skSignPack pkSanit skSanitPack : List Bool}
    (hSign :
      (pkSign, skSignPack) ∈ (ProbComp.eval ((mulSANPair S_sign S_sanit A).kgenSign n)).support)
    (hSanit :
      (pkSanit, skSanitPack) ∈ (ProbComp.eval ((mulSANPair S_sign S_sanit A).kgenSanit n)).support)
    (w : List Bool) :
    ProbComp.eval
        ((mulSANPair S_sign S_sanit A).lorSanitOracle A.adm A.applyMod
          pkSign skSignPack pkSanit skSanitPack false w) =
      ProbComp.eval
        ((mulSANPair S_sign S_sanit A).lorSanitOracle A.adm A.applyMod
          pkSign skSignPack pkSanit skSanitPack true w) := by
  rw [mulSANPair_kgenSign] at hSign
  obtain ⟨skSign, _, hpackSign⟩ := mem_support_mulSANKGen hSign
  dsimp only at hpackSign
  subst hpackSign
  rw [mulSANPair_kgenSanit] at hSanit
  obtain ⟨skSanit, _, hpackSanit⟩ := mem_support_mulSANKGen hSanit
  dsimp only at hpackSanit
  subst hpackSanit
  rw [SanitizableSignatureScheme.lorSanitOracle_apply,
    SanitizableSignatureScheme.lorSanitOracle_apply]
  rcases hdec : decLoRQuery.decode w with ⟨⟨msg₀, mod₀⟩, ⟨msg₁, mod₁⟩, ad⟩
  dsimp only
  cases heq : lorEquivalent A.adm A.applyMod msg₀ mod₀ msg₁ mod₁ ad
  · rfl
  · simp only [lorEquivalent, Bool.and_eq_true, beq_iff_eq] at heq
    rcases heq with ⟨⟨hadm₀, hadm₁⟩, hmodEq⟩
    have hfixEq : A.fixed ad msg₀ = A.fixed ad msg₁ := by
      rw [← A.fixed_applyMod ad mod₀ msg₀ hadm₀, hmodEq, A.fixed_applyMod ad mod₁ msg₁ hadm₁]
    simp only [Bool.false_eq_true, ↓reduceIte, mulSANPair_sign, mulSANPair_sanitize,
      mulSANSign_encPair, ProbComp.eval_bind, ProbComp.eval_pure]
    simp only [PMF.bind_bind, PMF.pure_bind]
    have hstep : ∀ (msg mod : List Bool), A.adm ad mod = true →
        (ProbComp.eval (S_sign.sign skSign (encFixedMsg (A.fixed ad msg) ad pkSanit))).bind
          (fun σ₁ ↦ (ProbComp.eval (S_sign.sign skSign (encFullMsg msg pkSanit pkSign))).bind
            (fun σ₂ ↦ (ProbComp.eval
              (mulSANSanitize S_sign S_sanit A msg mod (encTripleBits (σ₁, σ₂, ad))
                pkSign (encPairBits (pkSanit, skSanit)))).bind
              (fun res ↦ PMF.pure (encOptPairBits res)))) =
        (ProbComp.eval (S_sign.sign skSign (encFixedMsg (A.fixed ad msg) ad pkSanit))).bind
          (fun σ₁ ↦
            if S_sign.verify pkSign (encFixedMsg (A.fixed ad msg) ad pkSanit) σ₁ then
              (ProbComp.eval
                (S_sanit.sign skSanit (encFullMsg (A.applyMod mod msg) pkSanit pkSign))).bind
                (fun σ'₂ ↦ PMF.pure (encOptPairBits
                  (some (A.applyMod mod msg, encTripleBits (σ₁, σ'₂, ad)))))
            else
              PMF.pure (encOptPairBits none)) := by
      intro msg mod hadm
      refine PMF.bind_congr_on_support _ _ _ fun σ₁ _ ↦ ?_
      have hinner : ∀ σ₂,
          (ProbComp.eval
            (mulSANSanitize S_sign S_sanit A msg mod (encTripleBits (σ₁, σ₂, ad))
              pkSign (encPairBits (pkSanit, skSanit)))).bind
            (fun res ↦ PMF.pure (encOptPairBits res)) =
          if S_sign.verify pkSign (encFixedMsg (A.fixed ad msg) ad pkSanit) σ₁ then
            (ProbComp.eval
              (S_sanit.sign skSanit (encFullMsg (A.applyMod mod msg) pkSanit pkSign))).bind
              (fun σ'₂ ↦ PMF.pure (encOptPairBits
                (some (A.applyMod mod msg, encTripleBits (σ₁, σ'₂, ad)))))
          else
            PMF.pure (encOptPairBits none) := by
        intro σ₂
        rw [mulSANSanitize_enc, hadm, Bool.true_and]
        cases S_sign.verify pkSign (encFixedMsg (A.fixed ad msg) ad pkSanit) σ₁
        · simp [ProbComp.eval_pure]
        · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
            ↓reduceIte]
      simp_rw [hinner]
      exact PMF.bind_const _ _
    rw [hstep msg₀ mod₀ hadm₀, hstep msg₁ mod₁ hadm₁, hfixEq, hmodEq]

private theorem eval_interpret_congr {Op α : Type}
    (h₁ h₂ : Op × List Bool → ProbComp (List Bool))
    (heq : ∀ q, ProbComp.eval (h₁ q) = ProbComp.eval (h₂ q))
    (p : WordOracleComp Op α) :
    ProbComp.eval (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin h₁) p) =
      ProbComp.eval (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin h₂) p) := by
  induction p with
  | pure a =>
    simp [OracleComp.interpret_pure]
  | liftBind q k ih =>
    change ProbComp.eval (OracleComp.sumHandler ProbComp.unifFin h₁ q >>=
        fun x ↦ OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin h₁) (k x)) =
      ProbComp.eval (OracleComp.sumHandler ProbComp.unifFin h₂ q >>=
        fun x ↦ OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin h₂) (k x))
    rw [ProbComp.eval_bind, ProbComp.eval_bind]
    cases q with
    | inl m =>
      exact PMF.bind_congr_on_support _ _ _ fun x _ ↦ ih x
    | inr r =>
      change (ProbComp.eval (h₁ r)).bind _ = (ProbComp.eval (h₂ r)).bind _
      rw [heq r]
      exact PMF.bind_congr_on_support _ _ _ fun x _ ↦ ih x

/-- **Perfect bit-indistinguishability (`main.tex:394`)**: for every adversary (PPT or unbounded)
and every security parameter `n`, the `b = false` and `b = true` privacy experiments on
`mulSANPair S_sign S_sanit A` produce identical output distributions. -/
theorem eval_privacyBitGame_mulSANPair_eq
    (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem)
    (adversary : PrivacyAdversary) (n : ℕ) :
    ProbComp.eval
        ((mulSANPair S_sign S_sanit A).privacyBitGame A.adm A.applyMod adversary false n) =
      ProbComp.eval
        ((mulSANPair S_sign S_sanit A).privacyBitGame A.adm A.applyMod adversary true n) := by
  rw [SanitizableSignatureScheme.privacyBitGame_eq, SanitizableSignatureScheme.privacyBitGame_eq]
  simp only [ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pkSign, skSign⟩ hSign ↦ ?_
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pkSanit, skSanit⟩ hSanit ↦ ?_
  refine eval_interpret_congr _ _ (fun q ↦ ?_) _
  rcases q with ⟨op, w⟩
  cases op with
  | sign =>
    rw [SanitizableSignatureScheme.privacyOracle_sign,
      SanitizableSignatureScheme.privacyOracle_sign]
  | sanit =>
    rw [SanitizableSignatureScheme.privacyOracle_sanit,
      SanitizableSignatureScheme.privacyOracle_sanit]
  | lor =>
    rw [SanitizableSignatureScheme.privacyOracle_lor,
      SanitizableSignatureScheme.privacyOracle_lor]
    exact eval_lorSanitOracle_mulSANPair_eq S_sign S_sanit A n hSign hSanit w

/-- Every adversary (PPT or unbounded) has guessing advantage identically `0` in `EXP-Privacy`
against `mulSANPair S_sign S_sanit A`. -/
theorem guessingAdvantage_privacyGame_mulSANPair_eq_zero
    (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem)
    (adversary : PrivacyAdversary) (n : ℕ) :
    Game.guessingAdvantage
      (ProbComp.eval
        ((mulSANPair S_sign S_sanit A).privacyGame A.adm A.applyMod adversary n)) = 0 := by
  have hzero :
      Experiment.advantage
        ((mulSANPair S_sign S_sanit A).privacyBitGame A.adm A.applyMod adversary false n)
        ((mulSANPair S_sign S_sanit A).privacyBitGame A.adm A.applyMod adversary true n) = 0 := by
    simp only [Experiment.advantage,
      eval_privacyBitGame_mulSANPair_eq S_sign S_sanit A adversary n, Game.advantage_self]
  have htwo := Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit
    (fun b ↦ (mulSANPair S_sign S_sanit A).privacyBitGame A.adm A.applyMod adversary b n)
  rw [← SanitizableSignatureScheme.privacyGame_eq, hzero] at htwo
  have hmul : (2 : ℝ≥0) * Game.guessingAdvantage
      (ProbComp.eval
        ((mulSANPair S_sign S_sanit A).privacyGame A.adm A.applyMod adversary n)) = 0 :=
    htwo.symm
  exact (mul_eq_zero.mp hmul).resolve_left two_ne_zero

/-- **Theorem 2 (`main.tex:391-395`)** (two-scheme form): `mulSANPair S_sign S_sanit A` satisfies
privacy (unconditionally, with guessing advantage identically `0`). -/
theorem theorem_2_mulSANPair_privacy
    (S_sign S_sanit : WordSignatureScheme) (A : AdmSystem) :
    (mulSANPair S_sign S_sanit A).Private A.adm A.applyMod := by
  rw [SanitizableSignatureScheme.private_iff]
  intro adversary _
  simp_rw [guessingAdvantage_privacyGame_mulSANPair_eq_zero]
  exact negligible_zero

/-- **Theorem 2 (`main.tex:391-395`)**: the proposed `Mul-SAN` sanitizable signature scheme
provides privacy. -/
theorem theorem_2_mulSAN_privacy (S : WordSignatureScheme) (A : AdmSystem) :
    (mulSAN S A).Private A.adm A.applyMod := by
  rw [mulSAN_eq_mulSANPair]
  exact theorem_2_mulSANPair_privacy S S A

/-! ### Formalization-Note Witnesses (`main.tex:244-246` and `main.tex:284`) -/

/-- Trivial PPT privacy adversary that makes zero oracle queries and always guesses `false`. -/
def constFalsePrivacyAdversary : PrivacyAdversary :=
  fun _ _ ↦ pure false

/-- `constFalsePrivacyAdversary` is uniformly strict oracle PPT. -/
theorem isOraclePPT_constFalsePrivacyAdversary :
    IsOraclePPT encBool constFalsePrivacyAdversary := by
  exact (ComputableInPolyTime.const false).isOraclePPTOn

/-- **Formalization Note witness for Definition 4 (`main.tex:244-246`)**: for every sanitizable
signature scheme `S`, the constant-`false` PPT adversary wins `EXP-Privacy` with exact
probability `1 / 2` at every security parameter `n`, so the raw success probability
`Pr[EXP-Privacy = 1]` is never negligible; privacy must therefore be stated via the guessing
advantage `|Pr[EXP-Privacy = 1] - 1 / 2|` (as in Brzuska et al. 2009 and the paper's proof of
Theorem 2 at `main.tex:394`). -/
theorem not_negligible_privacyGame_succProbability (S : SanitizableSignatureScheme)
    (adm : List Bool → List Bool → Bool) (applyMod : List Bool → List Bool → List Bool) :
    (∀ n, Game.succProbability
      (ProbComp.eval (S.privacyGame adm applyMod constFalsePrivacyAdversary n)) = (1 / 2 : ℝ≥0)) ∧
    ¬ Negligible (fun n ↦ Game.succProbability
      (ProbComp.eval (S.privacyGame adm applyMod constFalsePrivacyAdversary n))) := by
  have hprob : ∀ n,
      Game.succProbability
        (ProbComp.eval (S.privacyGame adm applyMod constFalsePrivacyAdversary n)) =
        (1 / 2 : ℝ≥0) := by
    intro n
    have hbit : ∀ b, ProbComp.eval
        (S.privacyBitGame adm applyMod constFalsePrivacyAdversary b n) = PMF.pure false := by
      intro b
      rw [SanitizableSignatureScheme.privacyBitGame_eq]
      simp only [constFalsePrivacyAdversary, OracleComp.interpret_pure,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
    rw [SanitizableSignatureScheme.privacyGame_eq, Experiment.eval_guessBit]
    simp_rw [hbit, PMF.pure_map]
    simp [Game.succProbability, PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply,
      ENNReal.toNNReal_ofNat]
  refine ⟨hprob, ?_⟩
  simp_rw [hprob]
  exact not_negligible_const (by norm_num)

/-- **Formalization Note witness for `main.tex:284` (`≠` typo for `=`)**: if an admissible
modification changes the fixed part (`fixed ad msg' ≠ fixed ad msg`) and the hash function `H` is
injective on fixed-part encodings, then a valid fixed-part signature `σ₁` produced on `msg` cannot
verify on the modified message `msg'` under any deterministic multivariate public map `P`. -/
theorem mvSanitize_fails_of_fixed_ne {F : Type*} [Field F] [DecidableEq F] {n m : ℕ}
    (kpSign : MultivariateKeyPair F n m) (H : List Bool → (Fin m → F))
    (hHinj : Function.Injective H)
    (fixed : List Bool → List Bool → List Bool)
    (pkSanitBits ad msg msg' : List Bool)
    (hne : fixed ad msg' ≠ fixed ad msg)
    {σ₁ : Fin n → F}
    (hσ₁ : kpSign.sign (H (encFixedMsg (fixed ad msg) ad pkSanitBits)) = some σ₁) :
    kpSign.verify (H (encFixedMsg (fixed ad msg') ad pkSanitBits)) σ₁ = false := by
  have hP : kpSign.publicMap σ₁ = H (encFixedMsg (fixed ad msg) ad pkSanitBits) :=
    kpSign.publicMap_sign hσ₁
  have hneH :
      H (encFixedMsg (fixed ad msg) ad pkSanitBits) ≠
        H (encFixedMsg (fixed ad msg') ad pkSanitBits) := by
    intro hEq
    exact hne (encFixedMsg_injective (hHinj hEq)).1.symm
  rw [Bool.eq_false_iff]
  intro hv
  rw [kpSign.verify_eq_true_iff_mqSolution, MQSystem.isSolution_shift_iff,
    ← kpSign.publicMap_eq_eval_publicSystem, hP] at hv
  exact hneH hv

end Papers.arxiv_2312_16322

end
