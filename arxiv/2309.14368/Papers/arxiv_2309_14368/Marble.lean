module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinsong Xu, Wenjie Liu, Wenbin Yu, "Quantum
   forgery attacks on COPA,AES-COPA and marble authenticated encryption algorithms",
   arXiv:2309.14368, https://arxiv.org/abs/2309.14368, DOI:
   https://doi.org/10.1007/s11128-021-03036-w. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.QueryComplexity.Quantum.SimonSearch
public import Papers.arxiv_2309_14368.COPA
import Mathlib.Tactic.Ring

/-!
# Marble (v1.0, v1.1, v1.2) and Section 5 Quantum Forgery Attacks

This module formalizes the Marble authenticated encryption family (`v1.0`, `v1.1`, `v1.2`)
following `arXiv:2309.14368`, Section 2.1 (Table 1 and line 194) and Section 5 (Eqs. 24–25 and
lines 637–639):

* **State transition** `marbleTrans (x, y) = (x ⊕ y, 3x ⊕ y)` (Table 1, line 163) and the
  four-phase encryption/tag pipeline (`marbleInit`, `marbleProcessAD`, `marbleEncryptMsg`,
  `marbleTag`, `marbleEncrypt`), proving `marble_s1_eq_sum` matching Eq. (24) verbatim.
* **Section 5 secret-$L$ recovery (Eq. 25)**: Simon oracle `marbleS1Oracle`, period
  $s = \sigma \oplus 6L$, algebraic field inversion $L = 6^{-1}(s \oplus \sigma)$ via
  `c6_ne_zero`, and end-to-end quantum recovery via `Cslib.Quantum.simonAlg`.
* **Lu's universal message forgery (`main.tex:637`)**: using the recovered $L$, a single query on
  the $(d + 1)$-block message $\tilde{M} = M \| (\Sigma \oplus \tau \oplus 2^{d+1} L \oplus 2^d 7L)$
  yields the exact ciphertext $C$ and tag $T$ of $M$ across all Marble versions with empty AD.
* **Fuhr et al.'s 8-block AD forgery (`main.tex:639`)**: proves 4-block and 8-block identical
  masked-input cancellation of `(S₁, S₂)` (`marbleStep_eight_identical`), yielding valid AD
  forgeries for arbitrary `A` in `v1.1`, empty `A` in all versions, and arbitrary nonempty `A`
  (with final-block mask alignment) across `v1.0`, `v1.1`, and `v1.2`.

## Main definitions

* `Papers.arxiv_2309_14368.MarbleVersion`: `v1_0`, `v1_1`, `v1_2`.
* `Papers.arxiv_2309_14368.MarbleParams`: block permutations `E₁`, `E₂`, `E₃`, secret `L`,
  constants `const₀`, `const₁`, `const₂`, secret `τ`, and version.
* `Papers.arxiv_2309_14368.marbleTrans`, `Papers.arxiv_2309_14368.marbleStep`,
  `Papers.arxiv_2309_14368.marbleEncrypt`, `Papers.arxiv_2309_14368.marbleS1Oracle`.

## Main results

* `Papers.arxiv_2309_14368.marble_s1_eq_sum`: Eq. (24) closed form for $S_1$.
* `Papers.arxiv_2309_14368.marble_v1_2_eq_v1_0_full`: equivalence of `v1.2` and `v1.0` on full AD.
* `Papers.arxiv_2309_14368.marble_quantum_attack_lu_forgery`: end-to-end quantum recovery of $L$
  combined with Lu's universal forgery (`main.tex:637`).
* `Papers.arxiv_2309_14368.marble_fuhr_ad_forgery_v1_1`,
  `Papers.arxiv_2309_14368.marble_fuhr_ad_forgery_empty_AD`,
  `Papers.arxiv_2309_14368.marble_fuhr_ad_forgery_all_versions`: Fuhr et al.'s 8-block AD
  forgeries (`main.tex:639`).
-/

public section

namespace Papers.arxiv_2309_14368

open Cslib.QueryComplexity Cslib.Quantum Finset

/-! ### Marble Parameters, Versions, and `TRANS` (`arXiv:2309.14368`, Table 1 & line 194) -/

/-- The three versions of the Marble authenticated encryption algorithm (`arXiv:2309.14368`,
Section 2.1, line 194). -/
inductive MarbleVersion where
  /-- Marble v1.0 (`3^3` full / `3^4` fractional final AD mask). -/
  | v1_0
  /-- Marble v1.1 (`3^2` final AD mask). -/
  | v1_1
  /-- Marble v1.2 (`3^3` final AD mask). -/
  | v1_2
  deriving DecidableEq, Repr

/-- Keyed parameters of a Marble instance (`arXiv:2309.14368`, Table 1): three 128-bit permutations
`E₁`, `E₂`, `E₃`, the 128-bit secret masking value `L`, constants `const₀`, `const₁`, `const₂`,
secret `τ`, and version. -/
structure MarbleParams where
  /-- First 128-bit block permutation $E_1$ (4-round AES in the Marble spec). -/
  E₁ : Equiv.Perm GF128
  /-- Second 128-bit block permutation $E_2$ (4-round AES in the Marble spec). -/
  E₂ : Equiv.Perm GF128
  /-- Third 128-bit block permutation $E_3$ (4-round AES in the Marble spec). -/
  E₃ : Equiv.Perm GF128
  /-- 128-bit secret masking value $L$. -/
  L : GF128
  /-- First 128-bit initialization constant $\mathrm{Const}_0$. -/
  const₀ : GF128
  /-- Second 128-bit initialization constant $\mathrm{Const}_1$. -/
  const₁ : GF128
  /-- Third 128-bit initialization constant $\mathrm{Const}_2$. -/
  const₂ : GF128
  /-- 128-bit secret parameter $\tau$. -/
  τ : GF128
  /-- Marble specification version (`v1.0`, `v1.1`, or `v1.2`). -/
  version : MarbleVersion

/-- The Marble linear state-mixing transformation $\mathrm{TRANS}(x, y) = (x \oplus y, 3x \oplus y)$
(`arXiv:2309.14368`, Table 1, line 163). -/
noncomputable def marbleTrans (x y : GF128) : GF128 × GF128 :=
  (x + y, c3 * x + y)

/-- One round of Marble's two-rail state transition driven by `u = E₁(block ⊕ mask)`:
`(S₁', w) = TRANS(S₁, u)`, `z = E₂(w)`, `(S₂', t) = TRANS(S₂, z)`, returning `((S₁', S₂'), t)`. -/
noncomputable def marbleStep (p : MarbleParams) (st : GF128 × GF128) (u : GF128) :
    (GF128 × GF128) × GF128 :=
  let (s1', w) := marbleTrans st.1 u
  let z := p.E₂ w
  let (s2', t) := marbleTrans st.2 z
  ((s1', s2'), t)

/-- Phase 1 (Initialization) of Marble: start from `(const₁, const₂)` and absorb `E₁(const₀)` so
that $S_1 = \mathrm{Const}_1 \oplus E_1(\mathrm{Const}_0)$ (`arXiv:2309.14368`, Eq. 24). -/
noncomputable def marbleInit (p : MarbleParams) : GF128 × GF128 :=
  (marbleStep p (p.const₁, p.const₂) (p.E₁ p.const₀)).1

/-- Mask multiplier before $E_1$ on the final block of associated data for each Marble version and
fractionality flag (`arXiv:2309.14368`, Section 2.1, line 194):
* `v1.1`: $3^2$
* `v1.2`: $3^3$
* `v1.0`: $3^3$ if full (`fracA = false`), $3^4$ if fractional (`fracA = true`). -/
noncomputable def marbleADFinalCoeff (v : MarbleVersion) (fracA : Bool) : GF128 :=
  match v with
  | .v1_1 => c3 ^ 2
  | .v1_2 => c3 ^ 3
  | .v1_0 => if fracA then c3 ^ 4 else c3 ^ 3

/-- Mask before $E_1$ for block index `i` (0-based) of an AD list of length `len` (`i < len`). -/
noncomputable def marbleADMask (p : MarbleParams) (fracA : Bool) (len i : ℕ) : GF128 :=
  c2 ^ i * (if i + 1 = len then marbleADFinalCoeff p.version fracA else c3 ^ 2) * p.L

/-- Auxiliary fold for Phase 2 (Processing associated data). -/
noncomputable def marbleProcessADAux (p : MarbleParams) (fracA : Bool) (len : ℕ) :
    ℕ → GF128 × GF128 → List GF128 → GF128 × GF128
  | _, st, [] => st
  | i, st, a :: rest =>
      let u := p.E₁ (a + marbleADMask p fracA len i)
      marbleProcessADAux p fracA len (i + 1) (marbleStep p st u).1 rest

/-- Phase 2 (Processing associated data) of Marble (`arXiv:2309.14368`, Eq. 24 & line 194). -/
noncomputable def marbleProcessAD (p : MarbleParams) (A : List GF128) (fracA : Bool) :
    GF128 × GF128 :=
  marbleProcessADAux p fracA A.length 0 (marbleInit p) A

/-- Auxiliary fold for Phase 3 (Message encryption): processes $M[i+1]$ with input mask
$2^{i+1} L$ and ciphertext output mask $2^i \cdot 3 L$ (`arXiv:2309.14368`, Eq. 24 & line 637). -/
noncomputable def marbleEncryptMsgAux (p : MarbleParams) :
    ℕ → GF128 × GF128 → List GF128 → List GF128 × (GF128 × GF128)
  | _, st, [] => ([], st)
  | i, st, m :: rest =>
      let u := p.E₁ (m + c2 ^ (i + 1) * p.L)
      let (st', t) := marbleStep p st u
      let c := p.E₃ t + c2 ^ i * c3 * p.L
      let (cs, stFinal) := marbleEncryptMsgAux p (i + 1) st' rest
      (c :: cs, stFinal)

/-- Phase 3 (Message encryption) starting from post-AD state. -/
noncomputable def marbleEncryptMsg (p : MarbleParams) (A : List GF128) (fracA : Bool)
    (M : List GF128) : List GF128 × (GF128 × GF128) :=
  marbleEncryptMsgAux p 0 (marbleProcessAD p A fracA) M

/-- Phase 4 (Tag generation) final state and authentication tag (`arXiv:2309.14368`, Eq. 24 &
line 637): absorbs $E_1(\Sigma \oplus \tau \oplus 2^d \cdot 7 L)$ and outputs
$T = E_3(t) \oplus 2^{d-1} \cdot 3 \cdot 7 \cdot L$. -/
noncomputable def marbleFinalize (p : MarbleParams) (st : GF128 × GF128)
    (M : List GF128) : (GF128 × GF128) × GF128 :=
  let u := p.E₁ (copaChecksum M + p.τ + c2 ^ M.length * c7 * p.L)
  let (st', t) := marbleStep p st u
  let tag := p.E₃ t + c2 ^ (M.length - 1) * c3 * c7 * p.L
  (st', tag)

/-- Full Marble encryption returning ciphertext blocks `C` and tag `T`. -/
noncomputable def marbleEncrypt (p : MarbleParams) (A : List GF128) (fracA : Bool)
    (M : List GF128) : List GF128 × GF128 :=
  let (C, st) := marbleEncryptMsg p A fracA M
  (C, (marbleFinalize p st M).2)

/-- Final internal state $S_1$ after Phase 4 (`arXiv:2309.14368`, Eq. 24). -/
noncomputable def marbleFinalS1 (p : MarbleParams) (A : List GF128) (fracA : Bool)
    (M : List GF128) : GF128 :=
  let (_, st) := marbleEncryptMsg p A fracA M
  (marbleFinalize p st M).1.1

/-- Equivalence of Marble `v1.2` and `v1.0` on full associated data (`arXiv:2309.14368`,
Section 2.1, line 194). -/
theorem marble_v1_2_eq_v1_0_full (p : MarbleParams) (A M : List GF128) :
    marbleEncrypt { p with version := .v1_2 } A false M =
      marbleEncrypt { p with version := .v1_0 } A false M := by
  have hmask : ∀ len i,
      marbleADMask { p with version := .v1_2 } false len i =
        marbleADMask { p with version := .v1_0 } false len i := by
    intro len i
    simp [marbleADMask, marbleADFinalCoeff]
  have hAD : ∀ i st l,
      marbleProcessADAux { p with version := .v1_2 } false A.length i st l =
        marbleProcessADAux { p with version := .v1_0 } false A.length i st l := by
    intro i st l
    induction l generalizing i st with
    | nil => rfl
    | cons a rest ih =>
        simp only [marbleProcessADAux, hmask]
        exact ih (i + 1) _
  have hEnc : ∀ i st l,
      marbleEncryptMsgAux { p with version := .v1_2 } i st l =
        marbleEncryptMsgAux { p with version := .v1_0 } i st l := by
    intro i st l
    induction l generalizing i st with
    | nil => rfl
    | cons m rest ih =>
        simp only [marbleEncryptMsgAux, marbleStep, marbleTrans]
        rw [ih (i + 1) _]
  unfold marbleEncrypt marbleEncryptMsg marbleProcessAD marbleInit
  rw [hAD, hEnc]
  rfl

/-! ### Closed-Form $S_1$ Formula (Eq. 24) and Section 5 Quantum $L$-Recovery (Eq. 25) -/

/-- Sum of $E_1$-outputs over associated data blocks for Eq. (24). -/
noncomputable def marbleADSum (p : MarbleParams) (fracA : Bool) (len : ℕ) :
    ℕ → List GF128 → GF128
  | _, [] => 0
  | i, a :: rest => p.E₁ (a + marbleADMask p fracA len i) + marbleADSum p fracA len (i + 1) rest

/-- Sum of $E_1$-outputs over message blocks for Eq. (24). -/
noncomputable def marbleMsgSum (p : MarbleParams) : ℕ → List GF128 → GF128
  | _, [] => 0
  | i, m :: rest => p.E₁ (m + c2 ^ (i + 1) * p.L) + marbleMsgSum p (i + 1) rest

private lemma marbleProcessADAux_fst (p : MarbleParams) (fracA : Bool) (len : ℕ) :
    ∀ (i : ℕ) (st : GF128 × GF128) (A : List GF128),
      (marbleProcessADAux p fracA len i st A).1 = st.1 + marbleADSum p fracA len i A
  | _, _, [] => by simp [marbleProcessADAux, marbleADSum]
  | i, st, a :: rest => by
      simp only [marbleProcessADAux, marbleADSum]
      rw [marbleProcessADAux_fst p fracA len (i + 1) _ rest]
      simp only [marbleStep, marbleTrans]
      ring

private lemma marbleEncryptMsgAux_fst (p : MarbleParams) :
    ∀ (i : ℕ) (st : GF128 × GF128) (M : List GF128),
      (marbleEncryptMsgAux p i st M).2.1 = st.1 + marbleMsgSum p i M
  | _, _, [] => by simp [marbleEncryptMsgAux, marbleMsgSum]
  | i, st, m :: rest => by
      simp only [marbleEncryptMsgAux, marbleMsgSum]
      rw [marbleEncryptMsgAux_fst p (i + 1) _ rest]
      simp only [marbleStep, marbleTrans]
      ring

/-- **Closed form for internal state $S_1$ matching Eq. (24)** (`arXiv:2309.14368`, lines 610–615):
$$S_1 = \mathrm{Const}_1 \oplus E_1(\mathrm{Const}_0)
  \oplus \bigoplus_{i=1}^a E_1(A[i] \oplus \mathrm{mask}_A(i))
  \oplus \bigoplus_{j=1}^d E_1(M[j] \oplus 2^j L)
  \oplus E_1(\Sigma \oplus \tau \oplus 2^d \cdot 7 L).$$ -/
theorem marble_s1_eq_sum (p : MarbleParams) (A : List GF128) (fracA : Bool) (M : List GF128) :
    marbleFinalS1 p A fracA M =
      p.const₁ + p.E₁ p.const₀ + marbleADSum p fracA A.length 0 A + marbleMsgSum p 0 M +
        p.E₁ (copaChecksum M + p.τ + c2 ^ M.length * c7 * p.L) := by
  unfold marbleFinalS1 marbleFinalize marbleEncryptMsg marbleProcessAD marbleInit
  simp only [marbleStep, marbleTrans]
  rw [marbleEncryptMsgAux_fst, marbleProcessADAux_fst]

/-- The Section 5 Simon oracle $f(x) = S_1(A = \emptyset, M = x \| x \oplus \sigma)$
(`arXiv:2309.14368`, Eq. 25). -/
noncomputable def marbleS1Oracle (p : MarbleParams) (σ x : GF128) : GF128 :=
  marbleFinalS1 p [] false [x, x + σ]

/-- Explicit expansion of `marbleS1Oracle` matching Eq. (25) (`arXiv:2309.14368`, line 622; note
that the constant final term is $E_1(\sigma \oplus \tau \oplus 28L)$ since $2^2 \cdot 7 = 28$). -/
theorem marbleS1Oracle_eq (p : MarbleParams) (σ x : GF128) :
    marbleS1Oracle p σ x =
      p.const₁ + p.E₁ p.const₀ + p.E₁ (x + c2 * p.L) + p.E₁ (x + σ + c4 * p.L) +
        p.E₁ (σ + p.τ + c28 * p.L) := by
  unfold marbleS1Oracle
  rw [marble_s1_eq_sum]
  simp only [marbleADSum, marbleMsgSum, copaChecksum_cons, copaChecksum_nil, List.length_cons,
    List.length_nil, Nat.zero_add, pow_one, add_zero]
  have hsum : x + (x + σ) = σ := gf128_add_cancel_left x σ
  have h2 : c2 ^ (1 + 1) = c4 := c2_sq
  have h28 : c2 ^ (1 + 1) * c7 = c28 := c2_sq_mul_c7
  rw [hsum, h28, h2]
  ring

/-- Periodicity of `marbleS1Oracle` with period $s = \sigma \oplus 6L$ (`arXiv:2309.14368`,
Section 5, line 625). -/
theorem marbleS1Oracle_periodic (p : MarbleParams) (σ x : GF128) :
    marbleS1Oracle p σ (x + (σ + c6 * p.L)) = marbleS1Oracle p σ x := by
  rw [marbleS1Oracle_eq, marbleS1Oracle_eq]
  have h1 : x + (σ + c6 * p.L) + c2 * p.L = x + σ + c4 * p.L := by
    calc x + (σ + c6 * p.L) + c2 * p.L = x + σ + (c6 + c2) * p.L := by ring
      _ = x + σ + c4 * p.L := by rw [c6_add_c2]
  have h2 : x + (σ + c6 * p.L) + σ + c4 * p.L = x + c2 * p.L := by
    calc x + (σ + c6 * p.L) + σ + c4 * p.L = x + (σ + σ) + (c6 + c4) * p.L := by ring
      _ = x + c2 * p.L := by rw [gf128_add_self, add_zero, c6_add_c4]
  rw [h1, h2]
  ring

/-- Exact algebraic recovery of $L$ from the recovered Simon period $s = \sigma \oplus 6L$ in
`GF128` (`arXiv:2309.14368`, Section 5, line 625): $L = 6^{-1} \cdot (s \oplus \sigma)$. -/
theorem marble_recover_L (σ L : GF128) :
    c6⁻¹ * ((σ + c6 * L) + σ) = L := by
  have h1 : (σ + c6 * L) + σ = c6 * L := by
    rw [add_comm σ (c6 * L), gf128_add_cancel_right]
  rw [h1, inv_mul_cancel_left₀ c6_ne_zero]

/-! ### Lu's Universal Forgery Using Recovered $L$ (`arXiv:2309.14368`, Section 5, line 637) -/

private lemma marbleEncryptMsgAux_append (p : MarbleParams) :
    ∀ (i : ℕ) (st : GF128 × GF128) (M₁ M₂ : List GF128),
      marbleEncryptMsgAux p i st (M₁ ++ M₂) =
        let (c1, st1) := marbleEncryptMsgAux p i st M₁
        let (c2, st2) := marbleEncryptMsgAux p (i + M₁.length) st1 M₂
        (c1 ++ c2, st2)
  | i, st, [], M₂ => by simp [marbleEncryptMsgAux]
  | i, st, m :: rest, M₂ => by
      simp only [List.cons_append, marbleEncryptMsgAux, List.length_cons]
      rw [marbleEncryptMsgAux_append p (i + 1) _ rest M₂]
      have hlen : i + 1 + rest.length = i + (rest.length + 1) := by omega
      rw [hlen]

/-- **Lu's universal forgery on Marble (`arXiv:2309.14368`, Section 5, line 637)**: for any
nonempty $d$-block message $M$ (`M.length ≥ 1`) and any associated data `A` (in particular empty
AD across `v1.0`, `v1.1`, and `v1.2`), querying the Marble encryption oracle on the $(d + 1)$-block
message
$$\tilde{M} = M \| \bigl(\Sigma \oplus \tau \oplus 2^{d+1} L \oplus 2^d \cdot 7 L\bigr)$$
produces ciphertext $\tilde{C} = C \| \tilde{C}[d+1]$ where $C$ is the exact ciphertext for $M$ and
$$T(A, M) = \tilde{C}[d + 1] \oplus 2^d \cdot 3 \cdot L \oplus 2^{d-1} \cdot 3 \cdot 7 \cdot L.$$ -/
theorem marble_lu_forgery (p : MarbleParams) (A : List GF128) (fracA : Bool) (M : List GF128) :
    let m_ext := copaChecksum M + p.τ + c2 ^ (M.length + 1) * p.L + c2 ^ M.length * c7 * p.L
    let (C_ext, _) := marbleEncrypt p A fracA (M ++ [m_ext])
    let (C, T) := marbleEncrypt p A fracA M
    ∃ c_last : GF128,
      C_ext = C ++ [c_last] ∧
      T = c_last + c2 ^ M.length * c3 * p.L + c2 ^ (M.length - 1) * c3 * c7 * p.L := by
  dsimp only
  unfold marbleEncrypt marbleEncryptMsg marbleFinalize
  rw [marbleEncryptMsgAux_append]
  set res := marbleEncryptMsgAux p 0 (marbleProcessAD p A fracA) M
  simp only [zero_add, marbleEncryptMsgAux]
  have hmask : copaChecksum M + p.τ + c2 ^ (M.length + 1) * p.L + c2 ^ M.length * c7 * p.L +
      c2 ^ (M.length + 1) * p.L = copaChecksum M + p.τ + c2 ^ M.length * c7 * p.L := by
    calc copaChecksum M + p.τ + c2 ^ (M.length + 1) * p.L + c2 ^ M.length * c7 * p.L +
          c2 ^ (M.length + 1) * p.L
        = (copaChecksum M + p.τ + c2 ^ M.length * c7 * p.L) +
            (c2 ^ (M.length + 1) * p.L + c2 ^ (M.length + 1) * p.L) := by ring
      _ = copaChecksum M + p.τ + c2 ^ M.length * c7 * p.L := by rw [gf128_add_self, add_zero]
  rw [hmask]
  refine ⟨p.E₃ (marbleStep p res.2 (p.E₁ (copaChecksum M + p.τ + c2 ^ M.length * c7 * p.L))).2 +
    c2 ^ M.length * c3 * p.L, rfl, ?_⟩
  calc p.E₃ (marbleStep p res.2 (p.E₁ (copaChecksum M + p.τ + c2 ^ M.length * c7 * p.L))).2 +
        c2 ^ (M.length - 1) * c3 * c7 * p.L
      = p.E₃ (marbleStep p res.2 (p.E₁ (copaChecksum M + p.τ + c2 ^ M.length * c7 * p.L))).2 +
          (c2 ^ M.length * c3 * p.L + c2 ^ M.length * c3 * p.L) +
          c2 ^ (M.length - 1) * c3 * c7 * p.L := by rw [gf128_add_self, add_zero]
    _ = _ := by ring

/-- Exact specialization of `marble_lu_forgery` for $\tau = 0$ and empty AD (`arXiv:2309.14368`,
Section 5, line 637), valid simultaneously for Marble `v1.0`, `v1.1`, and `v1.2`. -/
theorem marble_lu_forgery_zero_tau (p : MarbleParams) (hτ : p.τ = 0) (M : List GF128) :
    let m_ext := copaChecksum M + c2 ^ (M.length + 1) * p.L + c2 ^ M.length * c7 * p.L
    let (C_ext, _) := marbleEncrypt p [] false (M ++ [m_ext])
    let (C, T) := marbleEncrypt p [] false M
    ∃ c_last : GF128,
      C_ext = C ++ [c_last] ∧
      T = c_last + c2 ^ M.length * c3 * p.L + c2 ^ (M.length - 1) * c3 * c7 * p.L := by
  simpa [hτ, add_zero] using marble_lu_forgery p [] false M

/-- **End-to-end quantum $L$-recovery and Lu universal forgery on Marble** (`arXiv:2309.14368`,
Section 5, Eqs. 24–25 and line 637): `Cslib.Quantum.simonAlg` recovers $s = \sigma \oplus 6L$,
field inversion yields $L = 6^{-1}(s \oplus \sigma)$, and `marble_lu_forgery` forges `(C, T)` for
every message `M` from a single $(d+1)$-block oracle query. -/
theorem marble_quantum_attack_lu_forgery {m_rounds N : ℕ}
    (E_idx : Fin N ≃ (Fin 128 → Bool) × Fin 128) (i₀ : Fin N)
    (p : MarbleParams) (σ : GF128) {p₀ : ℝ}
    (hσ : σ ≠ c6 * p.L)
    (hcoll : ∀ t : GF128, t ≠ 0 → t ≠ σ + c6 * p.L →
      (#{x : GF128 | marbleS1Oracle p σ x = marbleS1Oracle p σ (x + t)} : ℝ) / 2 ^ 128 ≤ p₀) :
    1 - (2 ^ 128 - 2) * ((1 + p₀) / 2) ^ m_rounds ≤
      measureProb (run (simonAlg m_rounds E_idx i₀) (simonInit i₀)
          (simonInput E_idx (toBitOracle (marbleS1Oracle p σ))) (m_rounds * 128))
        (simonFound m_rounds (gf128EquivBitString (σ + c6 * p.L))) ∧
    c6⁻¹ * ((σ + c6 * p.L) + σ) = p.L ∧
    ∀ (A : List GF128) (fracA : Bool) (M : List GF128),
      let m_ext := copaChecksum M + p.τ + c2 ^ (M.length + 1) * p.L + c2 ^ M.length * c7 * p.L
      ∃ c_last : GF128,
        (marbleEncrypt p A fracA (M ++ [m_ext])).1 = (marbleEncrypt p A fracA M).1 ++ [c_last] ∧
        (marbleEncrypt p A fracA M).2 =
          c_last + c2 ^ M.length * c3 * p.L + c2 ^ (M.length - 1) * c3 * c7 * p.L := by
  have hs_gf : σ + c6 * p.L ≠ 0 := by
    intro h
    apply hσ
    have h1 := congrArg (σ + ·) h
    simpa [gf128_add_cancel_left] using h1.symm
  have hs0 : gf128EquivBitString (σ + c6 * p.L) ≠ 0 := by
    intro h
    exact hs_gf (gf128EquivBitString.injective (by simpa using h))
  refine ⟨le_measureProb_simonFound_of_collisionBound E_idx i₀ hs0
    (toBitOracle_periodic (marbleS1Oracle_periodic p σ))
    (collisionProb_toBitOracle_le hcoll),
    marble_recover_L σ p.L,
    fun A fracA M => marble_lu_forgery p A fracA M⟩

/-! ### Fuhr et al.'s 8-Block Associated-Data Forgery (`arXiv:2309.14368`, Section 5, line 639) -/

/-- Repeating the same $E_1$-output `u` four times cancels the Marble state `(S₁, S₂)` completely.
-/
theorem marbleStep_four_identical (p : MarbleParams) (st : GF128 × GF128) (u : GF128) :
    let st1 := (marbleStep p st u).1
    let st2 := (marbleStep p st1 u).1
    let st3 := (marbleStep p st2 u).1
    (marbleStep p st3 u).1 = st := by
  rcases st with ⟨s1, s2⟩
  simp only [marbleStep, marbleTrans, Prod.mk.injEq]
  have hs1 : s1 + u + u = s1 := gf128_add_cancel_right s1 u
  rw [hs1]
  refine ⟨gf128_add_cancel_right s1 u, ?_⟩
  have hw2 : c3 * (s1 + u) + u = c3 * s1 + c2 * u := by
    calc c3 * (s1 + u) + u = c3 * s1 + (c3 + 1) * u := by ring
      _ = c3 * s1 + c2 * u := by rw [c3_add_one]
  rw [hw2]
  set z1 := p.E₂ (c3 * s1 + u)
  set z2 := p.E₂ (c3 * s1 + c2 * u)
  calc s2 + z1 + z2 + z1 + z2 = s2 + (z1 + z1) + (z2 + z2) := by ring
    _ = s2 := by rw [gf128_add_self, gf128_add_self, add_zero, add_zero]

/-- Repeating the same $E_1$-output `u` eight times leaves `(S₁, S₂)` invariant (Fuhr et al.'s
8-block cancellation property, `arXiv:2309.14368`, Section 5, line 639). -/
theorem marbleStep_eight_identical (p : MarbleParams) (st : GF128 × GF128) (u : GF128) :
    let step := fun s => (marbleStep p s u).1
    step^[8] st = st := by
  change (fun s => (marbleStep p s u).1)^[4] ((fun s => (marbleStep p s u).1)^[4] st) = st
  have h4 : ∀ s, (fun x => (marbleStep p x u).1)^[4] s = s := fun s =>
    marbleStep_four_identical p s u
  rw [h4, h4]

private lemma marbleProcessADAux_append (p : MarbleParams) (fracA : Bool) (len : ℕ) :
    ∀ (i : ℕ) (st : GF128 × GF128) (A B : List GF128),
      marbleProcessADAux p fracA len i st (A ++ B) =
        marbleProcessADAux p fracA len (i + A.length)
          (marbleProcessADAux p fracA len i st A) B
  | i, st, [], B => by simp [marbleProcessADAux]
  | i, st, a :: rest, B => by
      simp only [List.cons_append, marbleProcessADAux, List.length_cons]
      rw [marbleProcessADAux_append p fracA len (i + 1) _ rest B]
      have hlen : i + 1 + rest.length = i + (rest.length + 1) := by omega
      rw [hlen]

/-- Auxiliary 8-block AD chunk starting at index `start` (inside total AD length `start + 8`) whose
8 masked inputs all equal `v`. -/
noncomputable def marbleEightBlockChunk (p : MarbleParams) (fracA : Bool) (start : ℕ)
    (v : GF128) : List GF128 :=
  List.ofFn fun j : Fin 8 => v + marbleADMask p fracA (start + 8) (start + j.1)

private lemma marbleProcessADAux_eightChunk (p : MarbleParams) (fracA : Bool) (start : ℕ)
    (st : GF128 × GF128) (v : GF128) :
    marbleProcessADAux p fracA (start + 8) start st (marbleEightBlockChunk p fracA start v) =
      st := by
  unfold marbleEightBlockChunk
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, add_zero,
    marbleProcessADAux, gf128_add_cancel_right]
  exact marbleStep_eight_identical p st (p.E₁ v)

/-- **Fuhr et al.'s 8-block AD forgery on Marble `v1.1`** (`arXiv:2309.14368`, Section 5,
line 639): for ANY associated data `A`, ANY message `M`, and ANY target block value `v`, appending
the 8-block chunk `B = marbleEightBlockChunk p fracA A.length v` produces the exact same
ciphertext and tag `(C, T)` as `(A, M)`, with `A ++ B ≠ A`. -/
theorem marble_fuhr_ad_forgery_v1_1 (p : MarbleParams) (hv : p.version = .v1_1)
    (A : List GF128) (fracA : Bool) (M : List GF128) (v : GF128) :
    let B := marbleEightBlockChunk p fracA A.length v
    B.length = 8 ∧
    A ++ B ≠ A ∧
    marbleEncrypt p (A ++ B) fracA M = marbleEncrypt p A fracA M := by
  have hBlen : (marbleEightBlockChunk p fracA A.length v).length = 8 := by
    simp [marbleEightBlockChunk]
  have hne : A ++ marbleEightBlockChunk p fracA A.length v ≠ A := by
    intro h
    have hlen := congrArg List.length h
    simp [hBlen] at hlen
  refine ⟨hBlen, hne, ?_⟩
  have hAD : marbleProcessAD p (A ++ marbleEightBlockChunk p fracA A.length v) fracA =
      marbleProcessAD p A fracA := by
    unfold marbleProcessAD
    rw [List.length_append, hBlen, marbleProcessADAux_append, zero_add]
    have hprefix : ∀ (i : ℕ) (st : GF128 × GF128) (l : List GF128),
        marbleProcessADAux p fracA (A.length + 8) i st l =
          marbleProcessADAux p fracA A.length i st l := by
      intro i st l
      induction l generalizing i st with
      | nil => rfl
      | cons a rest ih =>
          simp only [marbleProcessADAux]
          have hmask : marbleADMask p fracA (A.length + 8) i =
              marbleADMask p fracA A.length i := by
            simp [marbleADMask, marbleADFinalCoeff, hv]
          rw [hmask]
          exact ih (i + 1) _
    rw [marbleProcessADAux_eightChunk, hprefix]
  unfold marbleEncrypt marbleEncryptMsg
  rw [hAD]

/-- **Fuhr et al.'s 8-block AD forgery on empty AD across ALL Marble versions (`v1.0`, `v1.1`,
`v1.2`)** (`arXiv:2309.14368`, Section 5, line 639). -/
theorem marble_fuhr_ad_forgery_empty_AD (p : MarbleParams) (fracA : Bool) (M : List GF128)
    (v : GF128) :
    let B := marbleEightBlockChunk p fracA 0 v
    B.length = 8 ∧
    B ≠ [] ∧
    marbleEncrypt p B fracA M = marbleEncrypt p [] fracA M := by
  have hBlen : (marbleEightBlockChunk p fracA 0 v).length = 8 := by
    simp [marbleEightBlockChunk]
  refine ⟨hBlen, by intro h; simp [h] at hBlen, ?_⟩
  have hAD : marbleProcessAD p (marbleEightBlockChunk p fracA 0 v) fracA =
      marbleProcessAD p [] fracA := by
    unfold marbleProcessAD
    rw [hBlen]
    simpa [marbleProcessADAux] using marbleProcessADAux_eightChunk p fracA 0 (marbleInit p) v
  unfold marbleEncrypt marbleEncryptMsg
  rw [hAD]

/-- **Fuhr et al.'s 8-block AD forgery for arbitrary nonempty AD across ALL Marble versions
(`v1.0`, `v1.1`, `v1.2`)** (`arXiv:2309.14368`, Section 5, line 639): aligning the boundary block
`a_last` to absorb the final-vs-non-final mask difference (a no-op in `v1.1`) and appending the
8-block chunk `B` produces the exact same `(C, T)` as `(A_init ++ [a_last], M)`. -/
theorem marble_fuhr_ad_forgery_all_versions (p : MarbleParams) (A_init : List GF128)
    (a_last : GF128) (fracA : Bool) (M : List GF128) (v : GF128) :
    let len := A_init.length + 1
    let a_adj := a_last + c2 ^ A_init.length * (marbleADFinalCoeff p.version fracA + c3 ^ 2) * p.L
    let B := marbleEightBlockChunk p fracA len v
    let A' := A_init ++ [a_adj] ++ B
    B.length = 8 ∧
    A' ≠ A_init ++ [a_last] ∧
    marbleEncrypt p A' fracA M = marbleEncrypt p (A_init ++ [a_last]) fracA M := by
  have hBlen : (marbleEightBlockChunk p fracA (A_init.length + 1) v).length = 8 := by
    simp [marbleEightBlockChunk]
  set a_adj := a_last + c2 ^ A_init.length * (marbleADFinalCoeff p.version fracA + c3 ^ 2) * p.L
  set B := marbleEightBlockChunk p fracA (A_init.length + 1) v
  have hne : A_init ++ [a_adj] ++ B ≠ A_init ++ [a_last] := by
    intro h
    have hlen := congrArg List.length h
    simp [B, hBlen] at hlen
  refine ⟨hBlen, hne, ?_⟩
  have hAD : marbleProcessAD p (A_init ++ [a_adj] ++ B) fracA =
      marbleProcessAD p (A_init ++ [a_last]) fracA := by
    unfold marbleProcessAD
    have hlen1 : (A_init ++ [a_adj] ++ B).length = A_init.length + 1 + 8 := by
      simp [B, hBlen]
    have hlen2 : (A_init ++ [a_last]).length = A_init.length + 1 := by simp
    rw [hlen1, hlen2, marbleProcessADAux_append, zero_add]
    have hlenA : (A_init ++ [a_adj]).length = A_init.length + 1 := by simp
    rw [hlenA, marbleProcessADAux_eightChunk]
    rw [marbleProcessADAux_append, marbleProcessADAux_append, zero_add]
    have hpref : ∀ (i : ℕ) (st : GF128 × GF128) (l : List GF128),
        i + l.length ≤ A_init.length →
        marbleProcessADAux p fracA (A_init.length + 1 + 8) i st l =
          marbleProcessADAux p fracA (A_init.length + 1) i st l := by
      intro i st l hle
      induction l generalizing i st with
      | nil => rfl
      | cons a rest ih =>
          simp only [marbleProcessADAux]
          have hne1 : i ≠ A_init.length + 8 := by simp at hle; omega
          have hne2 : i ≠ A_init.length := by simp at hle; omega
          have hmask : marbleADMask p fracA (A_init.length + 1 + 8) i =
              marbleADMask p fracA (A_init.length + 1) i := by
            simp [marbleADMask, hne1, hne2]
          rw [hmask]
          exact ih (i + 1) _ (by simp at hle; omega)
    rw [hpref 0 (marbleInit p) A_init (by omega)]
    simp only [marbleProcessADAux, marbleADMask]
    have hne_ext : A_init.length + 1 ≠ A_init.length + 1 + 8 := by omega
    simp only [hne_ext, ↓reduceIte]
    have hin : a_adj + c2 ^ A_init.length * c3 ^ 2 * p.L =
        a_last + c2 ^ A_init.length * marbleADFinalCoeff p.version fracA * p.L := by
      simp only [a_adj]
      calc a_last + c2 ^ A_init.length * (marbleADFinalCoeff p.version fracA + c3 ^ 2) * p.L +
            c2 ^ A_init.length * c3 ^ 2 * p.L
          = a_last + c2 ^ A_init.length * marbleADFinalCoeff p.version fracA * p.L +
              (c2 ^ A_init.length * c3 ^ 2 * p.L + c2 ^ A_init.length * c3 ^ 2 * p.L) := by ring
        _ = a_last + c2 ^ A_init.length * marbleADFinalCoeff p.version fracA * p.L := by
              rw [gf128_add_self, add_zero]
    rw [hin]
  unfold marbleEncrypt marbleEncryptMsg
  rw [hAD]

end Papers.arxiv_2309_14368
