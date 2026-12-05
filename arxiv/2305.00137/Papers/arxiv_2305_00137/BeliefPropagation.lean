module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Yang, Robert Calderbank,
   "Spatially-Coupled QLDPC Codes", arXiv:2305.00137 (v6), https://arxiv.org/abs/2305.00137,
   DOI: https://doi.org/10.22331/q-2025-04-07-1693. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00137.ToricCode
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# QLDPC Belief Propagation Decoder and Rigid Cycle Limit

Formalization of Section VI.B (`BP Decoders`, `graph/CN_2_VN.tex`, `graph/VN_2_CN.tex`),
the depolarization channel LLR initialization (`Section VI.D`), and Remark 10
(`Rigid Cycle Limit`, eq. (75)) of Siyi Yang and Robert Calderbank,
*Spatially-Coupled QLDPC Codes* (`arXiv:2305.00137v6`):

* Pauli and symplectic log-likelihood ratios (`pauliLLR`, `symplecticLLR`, `bpSymplecticBit`),
  VN-to-CN conversion map `bpFuncF`, and exact probabilistic soundness theorem `bpFuncF_pauliLLR`;
* Gallager check-node map `phiMap`, closed-form logarithm `phiMap_eq_log`, involution theorem
  `phiMap_inv`, and multiplicative hyperbolic-tangent box-plus identity (`bp_cn_prod_tanh`);
* Corrected CN-to-VN map `bpFuncG` vs. literal `bpFuncG_paper`, binary-likelihood soundness
  `pauliLLR_symplecticBinaryDist`, counterexample `counterexample_sec6b_bp_g_Y_typo` to the `Y`
  entry `(0, -l, 0)` on `SC_QLDPC_QuantumJournal.tex:1468`, and CSS equivalence
  `bpFuncG_paper_eq_of_css`;
* One full bipartite QLDPC BP iteration (`QLDPCBPIteration`, `bpVNUpdate`, `bpCNUpdate`,
  `bpHardDecision`) and depolarization channel LLR theorem (`depolarizing_channel_llr`);
* Remark 10 (`vnTypeDegree`, `cycles4`, `cycles4_isCycle`, `remark10_rigid_cycle4_lower_bound`,
  CSS specialization `remark10_css_lower_bound`, and toric specialization `remark10_toric_cycles4`).

## Formalization Notes
On `SC_QLDPC_QuantumJournal.tex:1468`, $g(l; Y)$ is written $(0, -l, 0)$ instead of $(-l, 0, -l)$;
see `counterexample_sec6b_bp_g_Y_typo`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_00137

open scoped BigOperators

/-! ### Section 1: Pauli and symplectic LLRs and VN-to-CN conversion `f` -/

/-- Binary symplectic bit `⟨v, S⟩_s` for variable-to-check BP messages. -/
def bpSymplecticBit (v S : PauliSymbol) : ZMod 2 := v.symplecticInner S

@[simp]
theorem bpSymplecticBit_apply (v S : PauliSymbol) :
    bpSymplecticBit v S = v.symplecticInner S := by rfl

/-- Three-component Pauli LLR vector `(log(p(X)/p(I)), log(p(Y)/p(I)), log(p(Z)/p(I)))`. -/
noncomputable def pauliLLR (p : PauliSymbol → ℝ) : ℝ × ℝ × ℝ :=
  (Real.log (p .X / p .I), Real.log (p .Y / p .I), Real.log (p .Z / p .I))

theorem pauliLLR_def (p : PauliSymbol → ℝ) :
    pauliLLR p = (Real.log (p .X / p .I), Real.log (p .Y / p .I), Real.log (p .Z / p .I)) := by
  rfl

/-- Symplectic-parity LLR `log(P[⟨v, S⟩_s = 0] / P[⟨v, S⟩_s = 1])`. -/
noncomputable def symplecticLLR (p : PauliSymbol → ℝ) (S : PauliSymbol) : ℝ :=
  Real.log
    ((∑ v : PauliSymbol, if v.symplecticInner S = 0 then p v else 0) /
     (∑ v : PauliSymbol, if v.symplecticInner S = 1 then p v else 0))

theorem symplecticLLR_def (p : PauliSymbol → ℝ) (S : PauliSymbol) :
    symplecticLLR p S = Real.log
      ((∑ v : PauliSymbol, if v.symplecticInner S = 0 then p v else 0) /
       (∑ v : PauliSymbol, if v.symplecticInner S = 1 then p v else 0)) := by rfl

/-- VN-to-CN LLR conversion function `f(l; S)` (`SC_QLDPC_QuantumJournal.tex:1458-1462`;
`0` for `S = I`). -/
noncomputable def bpFuncF (l : ℝ × ℝ × ℝ) : PauliSymbol → ℝ
  | .X => Real.log (1 + Real.exp l.1) - Real.log (Real.exp l.2.1 + Real.exp l.2.2)
  | .Y => Real.log (1 + Real.exp l.2.1) - Real.log (Real.exp l.2.2 + Real.exp l.1)
  | .Z => Real.log (1 + Real.exp l.2.2) - Real.log (Real.exp l.1 + Real.exp l.2.1)
  | .I => 0

@[simp] theorem bpFuncF_X (l : ℝ × ℝ × ℝ) :
    bpFuncF l .X = Real.log (1 + Real.exp l.1) - Real.log (Real.exp l.2.1 + Real.exp l.2.2) := by
  rfl
@[simp] theorem bpFuncF_Y (l : ℝ × ℝ × ℝ) :
    bpFuncF l .Y = Real.log (1 + Real.exp l.2.1) - Real.log (Real.exp l.2.2 + Real.exp l.1) := by
  rfl
@[simp] theorem bpFuncF_Z (l : ℝ × ℝ × ℝ) :
    bpFuncF l .Z = Real.log (1 + Real.exp l.2.2) - Real.log (Real.exp l.1 + Real.exp l.2.1) := by
  rfl
@[simp] theorem bpFuncF_I (l : ℝ × ℝ × ℝ) : bpFuncF l .I = 0 := by rfl

private theorem sum_pauliSymbol (f : PauliSymbol → ℝ) :
    (∑ v : PauliSymbol, f v) = f .I + f .X + f .Y + f .Z := by
  have h : (Finset.univ : Finset PauliSymbol) = {.I, .X, .Y, .Z} := rfl
  rw [h, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] <;>
    simp [add_assoc]

/-- **VN-to-CN LLR soundness theorem**: for any strictly positive distribution `p : PauliSymbol → ℝ`
and non-identity Pauli check `S ≠ .I`, `bpFuncF (pauliLLR p) S = symplecticLLR p S`. -/
theorem bpFuncF_pauliLLR {p : PauliSymbol → ℝ} (hp : ∀ q, 0 < p q) {S : PauliSymbol}
    (hS : S ≠ .I) : bpFuncF (pauliLLR p) S = symplecticLLR p S := by
  have hI := hp .I; have hX := hp .X; have hY := hp .Y; have hZ := hp .Z
  rw [symplecticLLR_def, pauliLLR_def]
  cases S with
  | I => exact absurd rfl hS
  | X =>
    simp only [bpFuncF_X, Real.exp_log (div_pos hX hI), Real.exp_log (div_pos hY hI),
      Real.exp_log (div_pos hZ hI), sum_pauliSymbol]
    have h0 : (if PauliSymbol.I.symplecticInner .X = 0 then p .I else 0) +
        (if PauliSymbol.X.symplecticInner .X = 0 then p .X else 0) +
        (if PauliSymbol.Y.symplecticInner .X = 0 then p .Y else 0) +
        (if PauliSymbol.Z.symplecticInner .X = 0 then p .Z else 0) = p .I + p .X := by
      simp [PauliSymbol.symplecticInner_def]
    have h1 : (if PauliSymbol.I.symplecticInner .X = 1 then p .I else 0) +
        (if PauliSymbol.X.symplecticInner .X = 1 then p .X else 0) +
        (if PauliSymbol.Y.symplecticInner .X = 1 then p .Y else 0) +
        (if PauliSymbol.Z.symplecticInner .X = 1 then p .Z else 0) = p .Y + p .Z := by
      simp [PauliSymbol.symplecticInner_def]
    rw [h0, h1, ← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp
  | Y =>
    simp only [bpFuncF_Y, Real.exp_log (div_pos hX hI), Real.exp_log (div_pos hY hI),
      Real.exp_log (div_pos hZ hI), sum_pauliSymbol]
    have h0 : (if PauliSymbol.I.symplecticInner .Y = 0 then p .I else 0) +
        (if PauliSymbol.X.symplecticInner .Y = 0 then p .X else 0) +
        (if PauliSymbol.Y.symplecticInner .Y = 0 then p .Y else 0) +
        (if PauliSymbol.Z.symplecticInner .Y = 0 then p .Z else 0) = p .I + p .Y := by
      simp [PauliSymbol.symplecticInner_def]
    have h1 : (if PauliSymbol.I.symplecticInner .Y = 1 then p .I else 0) +
        (if PauliSymbol.X.symplecticInner .Y = 1 then p .X else 0) +
        (if PauliSymbol.Y.symplecticInner .Y = 1 then p .Y else 0) +
        (if PauliSymbol.Z.symplecticInner .Y = 1 then p .Z else 0) = p .Z + p .X := by
      simp [PauliSymbol.symplecticInner_def]; ring
    rw [h0, h1, ← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp
  | Z =>
    simp only [bpFuncF_Z, Real.exp_log (div_pos hX hI), Real.exp_log (div_pos hY hI),
      Real.exp_log (div_pos hZ hI), sum_pauliSymbol]
    have h0 : (if PauliSymbol.I.symplecticInner .Z = 0 then p .I else 0) +
        (if PauliSymbol.X.symplecticInner .Z = 0 then p .X else 0) +
        (if PauliSymbol.Y.symplecticInner .Z = 0 then p .Y else 0) +
        (if PauliSymbol.Z.symplecticInner .Z = 0 then p .Z else 0) = p .I + p .Z := by
      simp [PauliSymbol.symplecticInner_def]
    have h1 : (if PauliSymbol.I.symplecticInner .Z = 1 then p .I else 0) +
        (if PauliSymbol.X.symplecticInner .Z = 1 then p .X else 0) +
        (if PauliSymbol.Y.symplecticInner .Z = 1 then p .Y else 0) +
        (if PauliSymbol.Z.symplecticInner .Z = 1 then p .Z else 0) = p .X + p .Y := by
      simp [PauliSymbol.symplecticInner_def]
    rw [h0, h1, ← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp

/-! ### Section 2: Gallager map `phiMap`, involution, and box-plus parity law -/

/-- Gallager check-node function $\phi(x) = -\log(\tanh(x/2))$
(`SC_QLDPC_QuantumJournal.tex:1491`). -/
noncomputable def phiMap (x : ℝ) : ℝ := -Real.log (Real.tanh (x / 2))

theorem phiMap_def (x : ℝ) : phiMap x = -Real.log (Real.tanh (x / 2)) := by rfl

theorem tanh_half_eq (x : ℝ) : Real.tanh (x / 2) = (Real.exp x - 1) / (Real.exp x + 1) := by
  rw [Real.tanh_eq]
  have he : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
    rw [← Real.exp_add, add_halves]
  rw [Real.exp_neg, ← he]
  have hpos : Real.exp (x / 2) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

theorem phiMap_eq_log {x : ℝ} (hx : 0 < x) :
    phiMap x = Real.log ((Real.exp x + 1) / (Real.exp x - 1)) := by
  have hexp : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  rw [phiMap_def, tanh_half_eq, ← Real.log_inv, inv_div]

theorem phiMap_pos {x : ℝ} (hx : 0 < x) : 0 < phiMap x := by
  have hexp : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  rw [phiMap_eq_log hx]
  exact Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)

/-- **Involution theorem**: $\phi(\phi(x)) = x$ for all $x > 0$. -/
theorem phiMap_inv {x : ℝ} (hx : 0 < x) : phiMap (phiMap x) = x := by
  have hexp : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have hpos : 0 < phiMap x := phiMap_pos hx
  rw [phiMap_eq_log hpos, phiMap_eq_log hx, Real.exp_log (div_pos (by linarith) (by linarith))]
  have hq : ((Real.exp x + 1) / (Real.exp x - 1) + 1) /
      ((Real.exp x + 1) / (Real.exp x - 1) - 1) = Real.exp x := by
    have hne : Real.exp x - 1 ≠ 0 := by linarith
    field_simp; ring
  rw [hq, Real.log_exp]

theorem exp_neg_phiMap {x : ℝ} (hx : 0 < x) :
    Real.exp (-phiMap x) = Real.tanh (x / 2) := by
  have hexp : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  rw [Real.exp_neg, phiMap_eq_log hx, Real.exp_log (div_pos (by linarith) (by linarith)),
    inv_div, tanh_half_eq]

theorem tanh_half_phiMap {x : ℝ} (hx : 0 < x) :
    Real.tanh (phiMap x / 2) = Real.exp (-x) := by
  have h := exp_neg_phiMap (phiMap_pos hx)
  rw [phiMap_inv hx] at h
  exact h.symm

/-- Two-input box-plus parity identity for `phiMap`. -/
theorem phiMap_boxPlus_tanh {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.tanh (phiMap (phiMap a + phiMap b) / 2) = Real.tanh (a / 2) * Real.tanh (b / 2) := by
  have hab : 0 < phiMap a + phiMap b := add_pos (phiMap_pos ha) (phiMap_pos hb)
  rw [tanh_half_phiMap hab, neg_add, Real.exp_add, exp_neg_phiMap ha, exp_neg_phiMap hb]

private theorem tanh_neg' (y : ℝ) : Real.tanh (-y) = -Real.tanh y := by
  rw [Real.tanh_eq, Real.tanh_eq, neg_neg]; ring

private theorem tanh_sign_mul (s u : ℝ) (hs : s = 1 ∨ s = -1) :
    Real.tanh (s * u / 2) = s * Real.tanh (u / 2) := by
  rcases hs with rfl | rfl
  · simp
  · rw [neg_one_mul, neg_div, tanh_neg', neg_one_mul]

private theorem real_sign_mul' (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;>
    rcases lt_trichotomy b 0 with hb | rfl | hb
  · simp [Real.sign_of_neg ha, Real.sign_of_neg hb, Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb)]
  · simp
  · simp [Real.sign_of_neg ha, Real.sign_of_pos hb, Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb)]
  · simp
  · simp
  · simp
  · simp [Real.sign_of_pos ha, Real.sign_of_neg hb, Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb)]
  · simp
  · simp [Real.sign_of_pos ha, Real.sign_of_pos hb, Real.sign_of_pos (mul_pos ha hb)]

private theorem real_sign_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Real.sign (∏ k ∈ s, f k) = ∏ k ∈ s, Real.sign (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih => rw [Finset.prod_insert has, Finset.prod_insert has, real_sign_mul', ih]

private theorem prod_sign_pm_one {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ k ∈ s, f k ≠ 0) :
    (∏ k ∈ s, Real.sign (f k)) = 1 ∨ (∏ k ∈ s, Real.sign (f k)) = -1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha := hf a (Finset.mem_insert_self a s)
    have hsi := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    rcases lt_or_gt_of_ne ha with h | h <;> rcases hsi with hs1 | hs1 <;>
      simp [Real.sign_of_neg, Real.sign_of_pos, h, hs1]

/-- **General check-node box-plus soundness theorem (`SC_QLDPC_QuantumJournal.tex:1491`)**:
for any nonempty neighbor set `s` with nonzero incoming VN-to-CN LLRs `L k`, the Gallager
signed-`φ` update satisfies $\tanh(L'_{c \to v}/2) = \prod_{k \in s} \tanh(L_k / 2)$. -/
theorem bp_cn_prod_tanh {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (L : ι → ℝ)
    (hL : ∀ k ∈ s, L k ≠ 0) :
    Real.tanh (((∏ k ∈ s, Real.sign (L k)) * phiMap (∑ k ∈ s, phiMap |L k|)) / 2) =
      ∏ k ∈ s, Real.tanh (L k / 2) := by
  have hpos_sum : 0 < ∑ k ∈ s, phiMap |L k| :=
    Finset.sum_pos (fun k hk ↦ phiMap_pos (abs_pos.mpr (hL k hk))) hs
  rw [tanh_sign_mul _ _ (prod_sign_pm_one s L hL), tanh_half_phiMap hpos_sum,
    ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [exp_neg_phiMap (abs_pos.mpr (hL k hk))]
  rcases lt_or_gt_of_ne (hL k hk) with h | h
  · rw [Real.sign_of_neg h, abs_of_neg h, neg_div, tanh_neg']; ring
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

/-! ### Section 3: CN-to-VN map `g`, Section VI.B `Y` note, and binary likelihoods -/

/-- Literal CN-to-VN map $g(l; S)$ printed on `SC_QLDPC_QuantumJournal.tex:1466-1470`
(with `0` at `S = I`). -/
def bpFuncG_paper (l : ℝ) : PauliSymbol → ℝ × ℝ × ℝ
  | .X => (0, -l, -l)
  | .Y => (0, -l, 0)
  | .Z => (-l, -l, 0)
  | .I => (0, 0, 0)

/-- Corrected CN-to-VN map $g(l; S)$ setting `-l` on anticommuting entries
(`(-l, 0, -l)` at `Y`). -/
def bpFuncG (l : ℝ) : PauliSymbol → ℝ × ℝ × ℝ
  | .X => (0, -l, -l)
  | .Y => (-l, 0, -l)
  | .Z => (-l, -l, 0)
  | .I => (0, 0, 0)

@[simp] theorem bpFuncG_X (l : ℝ) : bpFuncG l .X = (0, -l, -l) := by rfl
@[simp] theorem bpFuncG_Y (l : ℝ) : bpFuncG l .Y = (-l, 0, -l) := by rfl
@[simp] theorem bpFuncG_Z (l : ℝ) : bpFuncG l .Z = (-l, -l, 0) := by rfl
@[simp] theorem bpFuncG_I (l : ℝ) : bpFuncG l .I = (0, 0, 0) := by rfl

/-- Check-induced distribution on `PauliSymbol` with symplectic-parity LLR `l` for `S ≠ .I`. -/
noncomputable def symplecticBinaryDist (l : ℝ) (S v : PauliSymbol) : ℝ :=
  if v.symplecticInner S = 0 then Real.exp l / (2 * (1 + Real.exp l))
  else 1 / (2 * (1 + Real.exp l))

theorem symplecticBinaryDist_pos (l : ℝ) (S v : PauliSymbol) :
    0 < symplecticBinaryDist l S v := by
  dsimp [symplecticBinaryDist]; split_ifs <;> positivity

theorem symplecticBinaryDist_sum_one (l : ℝ) {S : PauliSymbol} (hS : S ≠ .I) :
    ∑ v : PauliSymbol, symplecticBinaryDist l S v = 1 := by
  rw [sum_pauliSymbol]; dsimp [symplecticBinaryDist]
  have hpos : 1 + Real.exp l ≠ 0 := by positivity
  cases S with
  | I => exact absurd rfl hS
  | X => simp [PauliSymbol.symplecticInner_def]; field_simp; ring
  | Y => simp [PauliSymbol.symplecticInner_def]; field_simp; ring
  | Z => simp [PauliSymbol.symplecticInner_def]; field_simp; ring

/-- `symplecticBinaryDist l S` realizes symplectic-parity LLR `l` for `S ≠ .I`. -/
theorem symplecticLLR_symplecticBinaryDist (l : ℝ) {S : PauliSymbol} (hS : S ≠ .I) :
    symplecticLLR (symplecticBinaryDist l S) S = l := by
  have hIX : PauliSymbol.I.symplecticInner .X = 0 := rfl
  have hIY : PauliSymbol.I.symplecticInner .Y = 0 := rfl
  have hIZ : PauliSymbol.I.symplecticInner .Z = 0 := rfl
  have hXY : PauliSymbol.X.symplecticInner .Y = 1 := rfl
  have hXZ : PauliSymbol.X.symplecticInner .Z = 1 := rfl
  have hYX : PauliSymbol.Y.symplecticInner .X = 1 := rfl
  have hYZ : PauliSymbol.Y.symplecticInner .Z = 1 := rfl
  have hZX : PauliSymbol.Z.symplecticInner .X = 1 := rfl
  have hZY : PauliSymbol.Z.symplecticInner .Y = 1 := rfl
  rw [symplecticLLR_def, sum_pauliSymbol, sum_pauliSymbol]; dsimp [symplecticBinaryDist]
  have hd : 2 * (1 + Real.exp l) ≠ 0 := by positivity
  cases S with
  | I => exact absurd rfl hS
  | X =>
    simp only [hIX, hYX, hZX, PauliSymbol.symplecticInner_self, one_ne_zero, zero_ne_one,
      ite_true, ite_false, add_zero, zero_add]
    conv_rhs => rw [← Real.log_exp l]
    congr 1; field_simp
  | Y =>
    simp only [hIY, hXY, hZY, PauliSymbol.symplecticInner_self, one_ne_zero, zero_ne_one,
      ite_true, ite_false, add_zero, zero_add]
    conv_rhs => rw [← Real.log_exp l]
    congr 1; field_simp
  | Z =>
    simp only [hIZ, hXZ, hYZ, PauliSymbol.symplecticInner_self, one_ne_zero, zero_ne_one,
      ite_true, ite_false, add_zero, zero_add]
    conv_rhs => rw [← Real.log_exp l]
    congr 1; field_simp

/-- **CN-to-VN soundness theorem**: `pauliLLR (symplecticBinaryDist l S) = bpFuncG l S`
for `S ≠ .I`. -/
theorem pauliLLR_symplecticBinaryDist (l : ℝ) {S : PauliSymbol} (hS : S ≠ .I) :
    pauliLLR (symplecticBinaryDist l S) = bpFuncG l S := by
  rw [pauliLLR_def]; dsimp [symplecticBinaryDist]
  have hd : 2 * (1 + Real.exp l) ≠ 0 := by positivity
  have h2 : (Real.exp l / (2 * (1 + Real.exp l))) / (Real.exp l / (2 * (1 + Real.exp l))) = 1 := by
    field_simp
  have hneg :
      Real.log ((1 + Real.exp l)⁻¹ * 2⁻¹ / (Real.exp l / (2 * (1 + Real.exp l)))) = -l := by
    rw [← Real.log_exp (-l)]; congr 1; rw [Real.exp_neg]; field_simp
  cases S with
  | I => exact absurd rfl hS
  | X => simp [PauliSymbol.symplecticInner_def, h2, hneg]
  | Y => simp [PauliSymbol.symplecticInner_def, h2, hneg]
  | Z => simp [PauliSymbol.symplecticInner_def, h2, hneg]

/-- **Formalization Note (`SC_QLDPC_QuantumJournal.tex:1468`)**: `bpFuncG_paper l .Y = (0, -l, 0)`
disagrees with the actual binary-to-Pauli likelihood ratio `(-l, 0, -l)` for every `l ≠ 0`
(witnessed at `l = 1`). -/
theorem counterexample_sec6b_bp_g_Y_typo :
    (∀ l : ℝ, l ≠ 0 →
      pauliLLR (symplecticBinaryDist l .Y) = bpFuncG l .Y ∧
      bpFuncG_paper l .Y ≠ pauliLLR (symplecticBinaryDist l .Y)) ∧
    bpFuncG_paper 1 .Y ≠ bpFuncG 1 .Y := by
  refine ⟨fun l hl ↦ ?_, by simp [bpFuncG_paper, bpFuncG]⟩
  have htrue := pauliLLR_symplecticBinaryDist l (by decide : PauliSymbol.Y ≠ .I)
  refine ⟨htrue, fun h ↦ hl ?_⟩
  rw [htrue] at h
  have h1 := congrArg Prod.fst h
  simpa [bpFuncG_paper, bpFuncG] using h1.symm

/-- For CSS checks (`S = .X` or `S = .Z`), `bpFuncG_paper` agrees with `bpFuncG`. -/
theorem bpFuncG_paper_eq_of_css (l : ℝ) {S : PauliSymbol} (hS : S ≠ .Y) :
    bpFuncG_paper l S = bpFuncG l S := by
  cases S with
  | I => rfl
  | X => rfl
  | Y => exact absurd rfl hS
  | Z => rfl

/-! ### Section 4: Full QLDPC BP iteration and depolarization channel LLR -/

private def addTriple (a b : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- Check neighbors of variable node `i`. -/
def bpVNNeighbors {r N : ℕ} (H : Matrix (Fin r) (Fin N) PauliSymbol) (i : Fin N) :
    Finset (Fin r) := Finset.univ.filter fun j ↦ H j i ≠ .I

/-- Variable neighbors of check node `j`. -/
def bpCNNeighbors {r N : ℕ} (H : Matrix (Fin r) (Fin N) PauliSymbol) (j : Fin r) :
    Finset (Fin N) := Finset.univ.filter fun i ↦ H j i ≠ .I

/-- VN-to-CN message update (`graph/VN_2_CN.tex` and `SC_QLDPC_QuantumJournal.tex:1475`). -/
noncomputable def bpVNUpdate {r N : ℕ} (H : Matrix (Fin r) (Fin N) PauliSymbol)
    (Lch : Fin N → ℝ × ℝ × ℝ) (Lcn : Fin r → Fin N → ℝ × ℝ × ℝ)
    (i : Fin N) (j : Fin r) : ℝ :=
  let nb := (bpVNNeighbors H i).erase j
  let sumOthers : ℝ × ℝ × ℝ :=
    (∑ k ∈ nb, (Lcn k i).1, ∑ k ∈ nb, (Lcn k i).2.1, ∑ k ∈ nb, (Lcn k i).2.2)
  bpFuncF (addTriple (Lch i) sumOthers) (H j i)

/-- CN-to-VN message update (`graph/CN_2_VN.tex` and `SC_QLDPC_QuantumJournal.tex:1491`). -/
noncomputable def bpCNUpdate {r N : ℕ} (H : Matrix (Fin r) (Fin N) PauliSymbol)
    (Lvn : Fin N → Fin r → ℝ) (j : Fin r) (i : Fin N) : ℝ × ℝ × ℝ :=
  let nb := (bpCNNeighbors H j).erase i
  let sgn := ∏ k ∈ nb, Real.sign (Lvn k j)
  let mag := phiMap (∑ k ∈ nb, phiMap |Lvn k j|)
  bpFuncG (sgn * mag) (H j i)

/-- One full synchronous QLDPC BP iteration: VN-to-CN followed by CN-to-VN updates. -/
noncomputable def QLDPCBPIteration {r N : ℕ} (H : Matrix (Fin r) (Fin N) PauliSymbol)
    (Lch : Fin N → ℝ × ℝ × ℝ) (Lcn : Fin r → Fin N → ℝ × ℝ × ℝ) :
    Fin r → Fin N → ℝ × ℝ × ℝ :=
  bpCNUpdate H (bpVNUpdate H Lch Lcn)

/-- Posterior marginal LLR at variable node `i` after a BP iteration. -/
noncomputable def bpMarginalLLR {r N : ℕ} (H : Matrix (Fin r) (Fin N) PauliSymbol)
    (Lch : Fin N → ℝ × ℝ × ℝ) (Lcn : Fin r → Fin N → ℝ × ℝ × ℝ) (i : Fin N) : ℝ × ℝ × ℝ :=
  let nb := bpVNNeighbors H i
  addTriple (Lch i)
    (∑ k ∈ nb, (Lcn k i).1, ∑ k ∈ nb, (Lcn k i).2.1, ∑ k ∈ nb, (Lcn k i).2.2)

/-- Hard decision from a Pauli LLR triple `(lX, lY, lZ)`. -/
noncomputable def bpHardDecision (l : ℝ × ℝ × ℝ) : PauliSymbol :=
  if l.1 ≤ 0 ∧ l.2.1 ≤ 0 ∧ l.2.2 ≤ 0 then .I
  else if l.2.1 ≤ l.1 ∧ l.2.2 ≤ l.1 then .X
  else if l.2.2 ≤ l.2.1 then .Y
  else .Z

/-- Symmetric depolarization channel distribution with total error probability `p`. -/
noncomputable def depolarizingDist (p : ℝ) : PauliSymbol → ℝ
  | .I => 1 - p | .X => p / 3 | .Y => p / 3 | .Z => p / 3

/-- **Depolarization channel LLR theorem (`SC_QLDPC_QuantumJournal.tex:1546`)**: for `0 < p < 1`,
`depolarizingDist p` is a strictly positive probability distribution with
`L_i^{ch} = (log(p/(3(1-p))), ...)`. -/
theorem depolarizing_channel_llr {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ q, 0 < depolarizingDist p q) ∧ (∑ q : PauliSymbol, depolarizingDist p q = 1) ∧
    pauliLLR (depolarizingDist p) =
      (Real.log (p / (3 * (1 - p))), Real.log (p / (3 * (1 - p))),
       Real.log (p / (3 * (1 - p)))) := by
  refine ⟨fun q ↦ by cases q <;> dsimp [depolarizingDist] <;> linarith, ?_, ?_⟩
  · rw [sum_pauliSymbol]; simp [depolarizingDist]; ring
  · rw [pauliLLR_def]; simp only [depolarizingDist]
    have hdiv : (p / 3) / (1 - p) = p / (3 * (1 - p)) := by rw [div_div, mul_comm 3 (1 - p)]
    rw [hdiv]

/-! ### Section 5: Section VI.D Remark 10 (`Rigid Cycle Limit`, eq. (75)) -/

/-- Binary Tanner-graph support indicator of a `PauliSymbol` (`0` for `I`, `1` for `X, Y, Z`). -/
def pauliSupportBit (p : PauliSymbol) : ZMod 2 := if p = .I then 0 else 1

@[simp] theorem pauliSupportBit_eq_one_iff (p : PauliSymbol) :
    pauliSupportBit p = 1 ↔ p ≠ .I := by cases p <;> decide

/-- Number of check nodes incident to variable node `i` with Pauli symbol `S`. -/
def vnTypeDegree {r N : ℕ} (H : Matrix (Fin r) (Fin N) PauliSymbol) (i : Fin N)
    (S : PauliSymbol) : ℕ :=
  (Finset.univ.filter fun a : Fin r ↦ H a i = S).card

/-- Unoriented 4-cycles `({a, b}, {i, j})` (`a ≠ b`, `i ≠ j`) in the support Tanner graph of `H`. -/
noncomputable def cycles4 {r N : ℕ} (H : Matrix (Fin r) (Fin N) PauliSymbol) :
    Finset (Sym2 (Fin r) × Sym2 (Fin N)) := by
  classical
  exact Finset.univ.filter fun pq ↦
    ¬pq.1.IsDiag ∧ ¬pq.2.IsDiag ∧ ∀ a ∈ pq.1, ∀ i ∈ pq.2, H a i ≠ .I

/-- Every element `(s(a, b), s(i, j)) ∈ cycles4 H` corresponds to a genuine length-4 `IsCycle`
walk in `tannerGraph (H.map pauliSupportBit)`. -/
theorem cycles4_isCycle {r N : ℕ} (H : Matrix (Fin r) (Fin N) PauliSymbol)
    {a b : Fin r} {i j : Fin N} (hmem : (s(a, b), s(i, j)) ∈ cycles4 H) :
    let B := H.map pauliSupportBit
    let u : Fin 3 → Fin N := ![i, j, i]
    let v : Fin 2 → Fin r := ![a, b]
    ∃ (hl : ∀ t : Fin 2, B (v t) (u t.castSucc) = 1)
      (hr : ∀ t : Fin 2, B (v t) (u t.succ) = 1),
      ((tannerWalk B 2 u v hl hr).copy rfl rfl).IsCycle ∧
      (tannerWalk B 2 u v hl hr).length = 4 := by
  simp only [cycles4, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff,
    Sym2.mem_iff] at hmem
  rcases hmem with ⟨hab, hij, hedge⟩
  intro B u v
  have hl : ∀ t : Fin 2, B (v t) (u t.castSucc) = 1 := fun t ↦ by
    fin_cases t <;> simp [B, u, v, hedge _ (Or.inl rfl) _ (Or.inl rfl),
      hedge _ (Or.inr rfl) _ (Or.inr rfl)]
  have hr : ∀ t : Fin 2, B (v t) (u t.succ) = 1 := fun t ↦ by
    fin_cases t <;> simp [B, u, v, hedge _ (Or.inl rfl) _ (Or.inr rfl),
      hedge _ (Or.inr rfl) _ (Or.inl rfl)]
  refine ⟨hl, hr, tannerClosedWalk_isCycle B 2 (by omega) u v hl hr rfl rfl ?_ ?_, by simp⟩
  · intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all [v]
  · intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all [u]

private def sympPairAt {r N : ℕ} (H : Matrix (Fin r) (Fin N) PauliSymbol)
    (p : Sym2 (Fin r)) (i : Fin N) : ZMod 2 :=
  p.lift ⟨fun a b ↦ (H a i).symplecticInner (H b i),
    fun a b ↦ PauliSymbol.symplecticInner_comm (H a i) (H b i)⟩

@[simp] private theorem sympPairAt_mk {r N : ℕ} (H : Matrix (Fin r) (Fin N) PauliSymbol)
    (a b : Fin r) (i : Fin N) :
    sympPairAt H s(a, b) i = (H a i).symplecticInner (H b i) := rfl

private theorem symplecticInner_eq_one_ne_I {p q : PauliSymbol} (h : p.symplecticInner q = 1) :
    p ≠ .I ∧ q ≠ .I := by
  cases p <;> cases q <;> simp_all [PauliSymbol.symplecticInner_def]

private theorem vn_anticomm_pairs_card {r N : ℕ} (H : Matrix (Fin r) (Fin N) PauliSymbol)
    (i : Fin N) :
    vnTypeDegree H i .X * vnTypeDegree H i .Y +
      vnTypeDegree H i .Y * vnTypeDegree H i .Z +
      vnTypeDegree H i .Z * vnTypeDegree H i .X =
    (Finset.univ.filter fun p : Sym2 (Fin r) ↦ ¬p.IsDiag ∧ sympPairAt H p i = 1).card := by
  classical
  let SX := Finset.univ.filter fun a : Fin r ↦ H a i = .X
  let SY := Finset.univ.filter fun a : Fin r ↦ H a i = .Y
  let SZ := Finset.univ.filter fun a : Fin r ↦ H a i = .Z
  let P : Finset (Fin r × Fin r) := (SX ×ˢ SY) ∪ (SY ×ˢ SZ) ∪ (SZ ×ˢ SX)
  have hdisj1 : Disjoint (SX ×ˢ SY) (SY ×ˢ SZ) := Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 ↦ by
    simp only [Finset.mem_product, Finset.mem_filter, SX, SY, SZ] at h1 h2
    rw [h1.1.2] at h2; cases h2.1.2
  have hdisj2 : Disjoint ((SX ×ˢ SY) ∪ (SY ×ˢ SZ)) (SZ ×ˢ SX) :=
    Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 ↦ by
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter, SX, SY, SZ] at h1 h2
      rcases h1 with h1 | h1
      · exact absurd (h1.1.2.symm.trans h2.1.2) (by decide)
      · exact absurd (h1.2.2.symm.trans h2.2.2) (by decide)
  have hPcard : P.card = vnTypeDegree H i .X * vnTypeDegree H i .Y +
      vnTypeDegree H i .Y * vnTypeDegree H i .Z +
      vnTypeDegree H i .Z * vnTypeDegree H i .X := by
    simp only [P, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_product, vnTypeDegree, SX, SY, SZ]
  rw [← hPcard]
  refine Finset.card_bij (fun ab _ ↦ s(ab.1, ab.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hab
    simp only [P, Finset.mem_union, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and, SX, SY, SZ] at hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff, sympPairAt_mk]
    rcases hab with (⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩ <;>
      exact ⟨fun h ↦ by subst h; exact absurd (ha.symm.trans hb) (by decide),
        by simp [ha, hb, PauliSymbol.symplecticInner_def]⟩
  · rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exfalso
      simp only [P, Finset.mem_union, Finset.mem_product, Finset.mem_filter, SX, SY, SZ] at h1 h2
      rcases h1 with (⟨ha1, hb1⟩ | ⟨ha1, hb1⟩) | ⟨ha1, hb1⟩ <;>
        rcases h2 with (⟨ha2, hb2⟩ | ⟨ha2, hb2⟩) | ⟨ha2, hb2⟩ <;>
        first
        | exact absurd (ha1.2.symm.trans hb2.2) (by decide)
        | exact absurd (hb1.2.symm.trans ha2.2) (by decide)
  · intro p hp
    induction p using Sym2.ind with | _ a b =>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff,
      sympPairAt_mk] at hp
    rcases hp with ⟨hab, hs⟩
    have hcases : (H a i = .X ∧ H b i = .Y) ∨ (H a i = .Y ∧ H b i = .X) ∨
        (H a i = .Y ∧ H b i = .Z) ∨ (H a i = .Z ∧ H b i = .Y) ∨
        (H a i = .Z ∧ H b i = .X) ∨ (H a i = .X ∧ H b i = .Z) := by
      cases hpa : H a i <;> cases hpb : H b i <;>
        simp_all [PauliSymbol.symplecticInner_def]
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨(a, b), by simp [P, SX, SY, ha, hb], rfl⟩
    · exact ⟨(b, a), by simp [P, SX, SY, ha, hb], Sym2.eq_swap⟩
    · exact ⟨(a, b), by simp [P, SY, SZ, ha, hb], rfl⟩
    · exact ⟨(b, a), by simp [P, SY, SZ, ha, hb], Sym2.eq_swap⟩
    · exact ⟨(a, b), by simp [P, SZ, SX, ha, hb], rfl⟩
    · exact ⟨(b, a), by simp [P, SZ, SX, ha, hb], Sym2.eq_swap⟩

private theorem even_antiCols_of_symp_zero {r N : ℕ}
    (H : Matrix (Fin r) (Fin N) PauliSymbol) (hsymp : pauliMatrixSymplectic H H = 0)
    (p : Sym2 (Fin r)) :
    Even (Finset.univ.filter fun i : Fin N ↦ sympPairAt H p i = 1).card := by
  classical
  refine Sym2.ind (fun a b ↦ ?_) p
  have hval : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
  have h0 : ∑ k : Fin N, (H a k).symplecticInner (H b k) = 0 := by
    have h := congrFun (congrFun hsymp a) b
    rwa [Matrix.zero_apply, pauliMatrixSymplectic_apply] at h
  have hfilt : (Finset.univ.filter fun i : Fin N ↦ (H a i).symplecticInner (H b i) = 1) =
      (Finset.univ.filter fun i : Fin N ↦ sympPairAt H s(a, b) i = 1) := by
    ext i; rw [Finset.mem_filter, Finset.mem_filter]; simp only [Finset.mem_univ, true_and,
      sympPairAt_mk]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (H a i).symplecticInner (H b i) = 1),
      (H a i).symplecticInner (H b i) =
      ((Finset.univ.filter fun i : Fin N ↦ sympPairAt H s(a, b) i = 1).card : ZMod 2) := by
    rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
      nsmul_eq_mul, mul_one, hfilt]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬(H a i).symplecticInner (H b i) = 1),
      (H a i).symplecticInner (H b i) = 0 := Finset.sum_eq_zero fun i hi ↦
    hval _ (Finset.mem_filter.mp hi).2
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin N ↦ (H a i).symplecticInner (H b i) = 1)
    (fun i : Fin N ↦ (H a i).symplecticInner (H b i))
  have hsum :
      ((Finset.univ.filter fun i : Fin N ↦ sympPairAt H s(a, b) i = 1).card : ZMod 2) = 0 := by
    rw [h1, h2, add_zero] at hsplit
    exact hsplit.trans h0
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp hsum)

private theorem card_le_two_mul_sym2_offDiag {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (heven : Even A.card) :
    A.card ≤ 2 * (Finset.univ.filter fun q : Sym2 α ↦ ¬q.IsDiag ∧ ∀ x ∈ q, x ∈ A).card := by
  let Q : Finset (Sym2 α) := Finset.univ.filter fun q : Sym2 α ↦ ¬q.IsDiag ∧ ∀ x ∈ q, x ∈ A
  have hfib : A.offDiag.card = ∑ q ∈ Q, (A.offDiag.filter fun ij ↦ s(ij.1, ij.2) = q).card := by
    refine Finset.card_eq_sum_card_fiberwise (f := fun ij : α × α ↦ s(ij.1, ij.2))
      fun ⟨i, j⟩ hij ↦ ?_
    rw [Finset.mem_coe, Finset.mem_offDiag] at hij
    simp only [Finset.mem_coe, Q, Finset.mem_filter, Finset.mem_univ, true_and,
      Sym2.mk_isDiag_iff, Sym2.mem_iff]
    exact ⟨hij.2.2, fun x hx ↦ by rcases hx with rfl | rfl <;> tauto⟩
  have h2 : ∀ q ∈ Q, (A.offDiag.filter fun ij ↦ s(ij.1, ij.2) = q).card = 2 := by
    intro q hq
    revert hq
    refine Sym2.ind (fun i j hq ↦ ?_) q
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff,
      Sym2.mem_iff] at hq
    have hne : (i, j) ≠ (j, i) := fun h ↦ hq.1 (congrArg Prod.fst h)
    have hset : A.offDiag.filter (fun ij ↦ s(ij.1, ij.2) = s(i, j)) = {(i, j), (j, i)} := by
      ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_offDiag, Sym2.eq_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨fun h ↦ h.2, fun h ↦ ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨hq.2 _ (Or.inl rfl), hq.2 _ (Or.inr rfl), hq.1⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨hq.2 _ (Or.inr rfl), hq.2 _ (Or.inl rfl), Ne.symm hq.1⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [hset, Finset.card_pair hne]
  have hoff : A.offDiag.card = 2 * Q.card := by
    rw [hfib, Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.offDiag_card] at hoff
  rcases heven with ⟨k, hk⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [hk]
  · have hm : 2 ≤ A.card := by omega
    have hineq : A.card ≤ A.card * A.card - A.card := by
      calc A.card = A.card * 1 := (mul_one _).symm
        _ ≤ A.card * (A.card - 1) := Nat.mul_le_mul_left _ (by omega)
        _ = A.card * A.card - A.card := Nat.mul_sub_one A.card A.card
    exact hineq.trans_eq hoff

/-- **Remark 10 (`SC_QLDPC_QuantumJournal.tex:1586-1589`, eq. (75))**: for any stabilizer check
matrix `H` with pairwise commuting rows (`pauliMatrixSymplectic H H = 0`),
$\frac{1}{2}\sum_{i=1}^N (d_i^X d_i^Y + d_i^Y d_i^Z + d_i^Z d_i^X) \le |\mathrm{cycles}_4(H)|$. -/
theorem remark10_rigid_cycle4_lower_bound {r N : ℕ} (H : Matrix (Fin r) (Fin N) PauliSymbol)
    (hsymp : pauliMatrixSymplectic H H = 0) :
    ∑ i : Fin N, (vnTypeDegree H i .X * vnTypeDegree H i .Y +
        vnTypeDegree H i .Y * vnTypeDegree H i .Z +
        vnTypeDegree H i .Z * vnTypeDegree H i .X) ≤ 2 * (cycles4 H).card ∧
      (1 / 2 : ℝ) * ∑ i : Fin N, ((vnTypeDegree H i .X * vnTypeDegree H i .Y +
        vnTypeDegree H i .Y * vnTypeDegree H i .Z +
        vnTypeDegree H i .Z * vnTypeDegree H i .X : ℕ) : ℝ) ≤ ((cycles4 H).card : ℝ) := by
  classical
  let P0 : Finset (Sym2 (Fin r)) := Finset.univ.filter fun p ↦ ¬p.IsDiag
  let antiCols : Sym2 (Fin r) → Finset (Fin N) := fun p ↦
    Finset.univ.filter fun i : Fin N ↦ sympPairAt H p i = 1
  have hsum_eq : (∑ i : Fin N, (vnTypeDegree H i .X * vnTypeDegree H i .Y +
      vnTypeDegree H i .Y * vnTypeDegree H i .Z +
      vnTypeDegree H i .Z * vnTypeDegree H i .X)) = ∑ p ∈ P0, (antiCols p).card := by
    simp_rw [vn_anticomm_pairs_card, Finset.card_filter]
    rw [Finset.sum_comm]
    simp_rw [P0, Finset.sum_filter, antiCols, Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : ¬p.IsDiag <;> simp [hp]
  have hle_sum : ∑ p ∈ P0, (antiCols p).card ≤
      2 * ∑ p ∈ P0, (Finset.univ.filter fun q : Sym2 (Fin N) ↦
        ¬q.IsDiag ∧ ∀ x ∈ q, x ∈ antiCols p).card := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    convert card_le_two_mul_sym2_offDiag (antiCols p) (even_antiCols_of_symp_zero H hsymp p)
  have hsub : ∑ p ∈ P0, (Finset.univ.filter fun q : Sym2 (Fin N) ↦
      ¬q.IsDiag ∧ ∀ x ∈ q, x ∈ antiCols p).card ≤ (cycles4 H).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun pq ↦ (pq.1, pq.2)) ?_ (fun _ _ _ _ h ↦ by
      exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
    rintro ⟨p, q⟩ hpq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      P0, antiCols] at hpq
    rcases hpq with ⟨hp, hq, hanti⟩
    induction p using Sym2.ind with | _ a₁ a₂ =>
    rw [Finset.mem_coe, cycles4, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hp, hq, fun a ha i hi ↦ ?_⟩
    have hs := hanti i hi
    simp only [sympPairAt_mk] at hs
    have hne := symplecticInner_eq_one_ne_I hs
    rcases Sym2.mem_iff.mp ha with rfl | rfl <;> [exact hne.1; exact hne.2]
  have hnat : ∑ i : Fin N, (vnTypeDegree H i .X * vnTypeDegree H i .Y +
      vnTypeDegree H i .Y * vnTypeDegree H i .Z +
      vnTypeDegree H i .Z * vnTypeDegree H i .X) ≤ 2 * (cycles4 H).card :=
    hsum_eq ▸ hle_sum.trans (Nat.mul_le_mul_left 2 hsub)
  refine ⟨hnat, ?_⟩
  have hr : (∑ i : Fin N, ((vnTypeDegree H i .X * vnTypeDegree H i .Y +
      vnTypeDegree H i .Y * vnTypeDegree H i .Z +
      vnTypeDegree H i .Z * vnTypeDegree H i .X : ℕ) : ℝ)) ≤ 2 * ((cycles4 H).card : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- **Remark 10 CSS specialization (`SC_QLDPC_QuantumJournal.tex:1589`)**: when `d^Y_i = 0`,
the bound reduces to $\frac{1}{2} \sum_i d_i^Z d_i^X \le |\mathrm{cycles}_4(H)|$. -/
theorem remark10_css_lower_bound {r N : ℕ} (H : Matrix (Fin r) (Fin N) PauliSymbol)
    (hsymp : pauliMatrixSymplectic H H = 0)
    (hcss : ∀ i : Fin N, vnTypeDegree H i .Y = 0) :
    ∑ i : Fin N, vnTypeDegree H i .Z * vnTypeDegree H i .X ≤ 2 * (cycles4 H).card ∧
      (1 / 2 : ℝ) * ∑ i : Fin N, ((vnTypeDegree H i .Z * vnTypeDegree H i .X : ℕ) : ℝ) ≤
        ((cycles4 H).card : ℝ) := by
  have h := remark10_rigid_cycle4_lower_bound H hsymp
  simpa [hcss] using h

/-- **Remark 10 toric specialization**: for the `d × d` toric code (`d ≥ 2`), every qubit has
`(d^X, d^Y, d^Z) = (2, 0, 2)` and `4 * d² ≤ (cycles4 M).card`. -/
theorem remark10_toric_cycles4 (d : ℕ) (hd : 2 ≤ d) :
    let M := flatten2DMatrix (twoDimSCMatrixTB 1 1 d d toricComponents)
    (∀ j : Fin (d * d * 2),
      vnTypeDegree M j .X = 2 ∧ vnTypeDegree M j .Y = 0 ∧ vnTypeDegree M j .Z = 2) ∧
      4 * d * d ≤ (cycles4 M).card := by
  intro M
  have hsymp : pauliMatrixSymplectic M M = 0 := by
    refine theorem1_twoDimSC_symplectic_eq_zero (by omega) (by omega) toricComponents ?_
    rw [toricComponents_def]
    exact (remark3_m1_m2_one_iff toricA toricB toricC toricD).mpr example4_toric_conditions
  have hd0 : 0 < d := by omega
  have : NeZero d := ⟨by omega⟩
  have hne1 : ∀ x : Fin d, x ≠ x + 1 := fun x h ↦ by
    have h0 : (1 : Fin d) = 0 := add_left_cancel (h.symm.trans (add_zero x).symm)
    have h1 := congrArg Fin.val h0
    simp [Nat.mod_eq_of_lt (by omega : 1 < d)] at h1
  have hdeg : ∀ j : Fin (d * d * 2),
      vnTypeDegree M j .X = 2 ∧ vnTypeDegree M j .Y = 0 ∧ vnTypeDegree M j .Z = 2 := by
    intro j
    obtain ⟨⟨c₁, c₂, cb⟩, rfl⟩ := (flatten2DEquiv d d 2).surjective j
    have hsub0 : ∀ i c : Fin d, ((i - c : Fin d) : ℕ) = 0 ↔ i = c := fun i c ↦ by
      rw [← sub_eq_zero (a := i) (b := c), Fin.ext_iff]; rfl
    have hsub1 : ∀ i c : Fin d, ((i - c : Fin d) : ℕ) = 1 ↔ i = c + 1 := fun i c ↦ by
      have h1 : ((1 : Fin d) : ℕ) = 1 := Nat.mod_eq_of_lt (by omega : 1 < d)
      rw [← h1, ← Fin.ext_iff, sub_eq_iff_eq_add, add_comm]
    have hM_eq : ∀ (i₁ i₂ : Fin d) (rb : Fin 2),
        M (flatten2DEquiv d d 2 (i₁, i₂, rb)) (flatten2DEquiv d d 2 (c₁, c₂, cb)) =
          twoDimSCMatrixTB 1 1 d d toricComponents (i₁, i₂, rb) (c₁, c₂, cb) := fun i₁ i₂ rb ↦ by
      simp [M, flatten2DMatrix_apply]
    have hy0 : vnTypeDegree M (flatten2DEquiv d d 2 (c₁, c₂, cb)) .Y = 0 := by
      rw [vnTypeDegree, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _; obtain ⟨⟨i₁, i₂, rb⟩, rfl⟩ := (flatten2DEquiv d d 2).surjective r
      rw [hM_eq, toricComponents_def, example2_twoDimSCMatrixTB]
      split_ifs <;> fin_cases rb <;> fin_cases cb <;>
        simp [toricA_def, toricB_def, toricC_def, toricD_def]
    have hX_mem : ∀ (S : PauliSymbol) (f : Fin d × Fin d × Fin 2 → Prop),
        (∀ i₁ i₂ rb, (M (flatten2DEquiv d d 2 (i₁, i₂, rb))
          (flatten2DEquiv d d 2 (c₁, c₂, cb)) = S ↔ f (i₁, i₂, rb))) →
        ∀ p₁ p₂ : Fin d × Fin d × Fin 2, p₁ ≠ p₂ →
        (∀ i₁ i₂ rb, f (i₁, i₂, rb) ↔ (i₁, i₂, rb) = p₁ ∨ (i₁, i₂, rb) = p₂) →
        vnTypeDegree M (flatten2DEquiv d d 2 (c₁, c₂, cb)) S = 2 := by
      intro S f hf p₁ p₂ hp12 hiff
      have hfilt : (Finset.univ.filter fun r ↦ M r (flatten2DEquiv d d 2 (c₁, c₂, cb)) = S) =
          {flatten2DEquiv d d 2 p₁, flatten2DEquiv d d 2 p₂} := by
        ext r; obtain ⟨⟨i₁, i₂, rb⟩, rfl⟩ := (flatten2DEquiv d d 2).surjective r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, hf, hiff, (flatten2DEquiv d d 2).apply_eq_iff_eq]
      rw [vnTypeDegree, hfilt, Finset.card_pair ((flatten2DEquiv d d 2).injective.ne hp12)]
    fin_cases cb
    · refine ⟨?_, hy0, ?_⟩
      · refine hX_mem .X (fun p ↦ (p = (c₁, c₂, 0)) ∨ (p = (c₁, c₂ + 1, 0))) ?_
          (c₁, c₂, 0) (c₁, c₂ + 1, 0) (fun h ↦ hne1 c₂ (congrArg (fun x ↦ x.2.1) h))
          (fun _ _ _ ↦ Iff.rfl)
        intro i₁ i₂ rb
        rw [hM_eq, toricComponents_def, example2_twoDimSCMatrixTB]
        simp only [hsub0, hsub1]
        by_cases h1 : i₁ = c₁ <;> by_cases h1' : i₁ = c₁ + 1 <;>
          by_cases h2 : i₂ = c₂ <;> by_cases h2' : i₂ = c₂ + 1 <;> fin_cases rb <;>
          simp [h1, h1', h2, h2', toricA_def, toricB_def, toricC_def, toricD_def,
            hne1 c₂, (hne1 c₁).symm, (hne1 c₂).symm]
      · refine hX_mem .Z (fun p ↦ (p = (c₁, c₂ + 1, 1)) ∨ (p = (c₁ + 1, c₂, 1))) ?_
          (c₁, c₂ + 1, 1) (c₁ + 1, c₂, 1) (fun h ↦ hne1 c₁ (congrArg Prod.fst h))
          (fun _ _ _ ↦ Iff.rfl)
        intro i₁ i₂ rb
        rw [hM_eq, toricComponents_def, example2_twoDimSCMatrixTB]
        simp only [hsub0, hsub1]
        by_cases h1 : i₁ = c₁ <;> by_cases h1' : i₁ = c₁ + 1 <;>
          by_cases h2 : i₂ = c₂ <;> by_cases h2' : i₂ = c₂ + 1 <;> fin_cases rb <;>
          simp [h1, h1', h2, h2', toricA_def, toricB_def, toricC_def, toricD_def,
            hne1 c₁, hne1 c₂, (hne1 c₁).symm, (hne1 c₂).symm]
    · refine ⟨?_, hy0, ?_⟩
      · refine hX_mem .X (fun p ↦ (p = (c₁, c₂ + 1, 0)) ∨ (p = (c₁ + 1, c₂, 0))) ?_
          (c₁, c₂ + 1, 0) (c₁ + 1, c₂, 0) (fun h ↦ hne1 c₁ (congrArg Prod.fst h))
          (fun _ _ _ ↦ Iff.rfl)
        intro i₁ i₂ rb
        rw [hM_eq, toricComponents_def, example2_twoDimSCMatrixTB]
        simp only [hsub0, hsub1]
        by_cases h1 : i₁ = c₁ <;> by_cases h1' : i₁ = c₁ + 1 <;>
          by_cases h2 : i₂ = c₂ <;> by_cases h2' : i₂ = c₂ + 1 <;> fin_cases rb <;>
          simp [h1, h1', h2, h2', toricA_def, toricB_def, toricC_def, toricD_def,
            hne1 c₁, hne1 c₂, (hne1 c₁).symm, (hne1 c₂).symm]
      · refine hX_mem .Z (fun p ↦ (p = (c₁ + 1, c₂, 1)) ∨ (p = (c₁ + 1, c₂ + 1, 1))) ?_
          (c₁ + 1, c₂, 1) (c₁ + 1, c₂ + 1, 1) (fun h ↦ hne1 c₂ (congrArg (fun x ↦ x.2.1) h))
          (fun _ _ _ ↦ Iff.rfl)
        intro i₁ i₂ rb
        rw [hM_eq, toricComponents_def, example2_twoDimSCMatrixTB]
        simp only [hsub0, hsub1]
        by_cases h1 : i₁ = c₁ <;> by_cases h1' : i₁ = c₁ + 1 <;>
          by_cases h2 : i₂ = c₂ <;> by_cases h2' : i₂ = c₂ + 1 <;> fin_cases rb <;>
          simp [h1, h1', h2, h2', toricA_def, toricB_def, toricC_def, toricD_def,
            hne1 c₁, hne1 c₂, (hne1 c₁).symm, (hne1 c₂).symm]
  have hcss := (remark10_css_lower_bound M hsymp (fun j ↦ (hdeg j).2.1)).1
  have hsum : ∑ j : Fin (d * d * 2), vnTypeDegree M j .Z * vnTypeDegree M j .X =
      2 * (4 * d * d) := by
    simp_rw [fun j ↦ (hdeg j).1, fun j ↦ (hdeg j).2.2]
    simp; ring
  rw [hsum] at hcss
  exact ⟨hdeg, by omega⟩

end Papers.arxiv_2305_00137
