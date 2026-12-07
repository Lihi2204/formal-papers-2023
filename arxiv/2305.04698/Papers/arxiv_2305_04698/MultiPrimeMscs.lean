module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Roy, Sudhan Majhi, "Direct
   Constructions of Multiple Shift Complementary Sets of Flexible Lengths", arXiv:2305.04698
   (v2), https://arxiv.org/abs/2305.04698. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04698.SinglePrimeMscs

/-!
# Multi-Prime Multiple Shift Complementary Sets

Formalization of the multi-prime constructions from Section III (`Construction`) of
`arXiv:2305.04698v2` ("Direct Constructions of Multiple Shift Complementary Sets of Flexible
Lengths" by Abhishek Roy and Sudhan Majhi):

1. **Multi-prime parameter equivalence and phase-coded families**: defines
   `Papers.arxiv_2305_04698.multiGammaEquiv` identifying `Fin (∏ α : Fin k, p α)` with
   `∀ α : Fin k, Fin (p α)`, the tail-restricted block function
   `Papers.arxiv_2305_04698.multiPrimeBlockFun`, the multi-prime phase function
   `Papers.arxiv_2305_04698.multiPrimePhaseFun`, and the complex sequence family
   `Papers.arxiv_2305_04698.multiPrimePhaseSeq` of size $\prod_{\alpha=1}^k p_\alpha$ and
   length $\prod_{\alpha=1}^k p_\alpha^{m_\alpha}$, together with evaluation lemmas and pairwise
   distinctness (`Papers.arxiv_2305_04698.injective_multiPrimePhaseSeq`).
2. **Multi-prime MSCS and Golay complementary set theorems**: proves by induction on $k$ via
   Kronecker product decomposition that `Papers.arxiv_2305_04698.multiPrimePhaseSeq` forms a
   $\left(\prod_{\alpha=1}^k p_\alpha, \prod_{\alpha=1}^k p_\alpha^{m_\alpha},
   \prod_{\alpha=1}^k p_\alpha^{s_\alpha - 1}\right)$-MSCS under the block-coprimality condition
   (`Papers.arxiv_2305_04698.thm_gen`), specializes to pairwise distinct primes
   (`Papers.arxiv_2305_04698.thm_gen_pairwise_ne`), and specializes to Golay complementary sets
   when $s_\alpha = 1$ for arbitrary primes (`Papers.arxiv_2305_04698.remark_1`).
3. **Extended multi-prime MSCS construction**: defines
   `Papers.arxiv_2305_04698.extendedMultiPrimePhaseFun` and
   `Papers.arxiv_2305_04698.extendedMultiPrimePhaseSeq` of length
   $p_{\mathrm{ext}} \prod_{\alpha=1}^k p_\alpha^{m_\alpha}$, proves pairwise distinctness
   (`Papers.arxiv_2305_04698.injective_extendedMultiPrimePhaseSeq`), and establishes the
   $\left(\prod_{\alpha=1}^k p_\alpha, p_{\mathrm{ext}} \prod_{\alpha=1}^k p_\alpha^{m_\alpha},
   p_{\mathrm{ext}}\right)$-MSCS property (`Papers.arxiv_2305_04698.thm_gen_2` and
   `Papers.arxiv_2305_04698.thm_gen_2_of_pairwise_ne`).

## Main declarations

* `Papers.arxiv_2305_04698.multiGammaEquiv`,
  `Papers.arxiv_2305_04698.multiGammaEquiv_apply`,
  `Papers.arxiv_2305_04698.multiGammaEquiv_zero`,
  `Papers.arxiv_2305_04698.multiGammaEquiv_one`,
  `Papers.arxiv_2305_04698.multiGammaEquiv_mul_add`: mixed-radix equivalence for multi-prime
  family indices.
* `Papers.arxiv_2305_04698.multiPrimeBlockFun`,
  `Papers.arxiv_2305_04698.multiPrimeBlockFun_def`,
  `Papers.arxiv_2305_04698.multiPrimeBlockFun_apply`,
  `Papers.arxiv_2305_04698.multiPrimeBlockFun_s_eq_one`,
  `Papers.arxiv_2305_04698.multiPrimePhaseFun`,
  `Papers.arxiv_2305_04698.multiPrimePhaseFun_def`,
  `Papers.arxiv_2305_04698.multiPrimePhaseFun_apply`,
  `Papers.arxiv_2305_04698.multiPrimePhaseFun_succ`,
  `Papers.arxiv_2305_04698.multiPrimePhaseSeq`,
  `Papers.arxiv_2305_04698.multiPrimePhaseSeq_def`,
  `Papers.arxiv_2305_04698.multiPrimePhaseSeq_apply`,
  `Papers.arxiv_2305_04698.injective_multiPrimePhaseSeq`: multi-prime block functions, phase
  functions, and phase-coded sequence families.
* `Papers.arxiv_2305_04698.thm_gen`,
  `Papers.arxiv_2305_04698.thm_gen_pairwise_ne`,
  `Papers.arxiv_2305_04698.remark_1`: multi-prime MSCS and Golay complementary set theorems.
* `Papers.arxiv_2305_04698.extendedMultiPrimePhaseFun`,
  `Papers.arxiv_2305_04698.extendedMultiPrimePhaseFun_def`,
  `Papers.arxiv_2305_04698.extendedMultiPrimePhaseFun_apply`,
  `Papers.arxiv_2305_04698.extendedMultiPrimePhaseFun_eq_sum`,
  `Papers.arxiv_2305_04698.extendedMultiPrimePhaseSeq`,
  `Papers.arxiv_2305_04698.extendedMultiPrimePhaseSeq_def`,
  `Papers.arxiv_2305_04698.extendedMultiPrimePhaseSeq_apply`,
  `Papers.arxiv_2305_04698.extendedMultiPrimePhaseSeq_mul_add`,
  `Papers.arxiv_2305_04698.injective_extendedMultiPrimePhaseSeq`,
  `Papers.arxiv_2305_04698.thm_gen_2`,
  `Papers.arxiv_2305_04698.thm_gen_2_of_pairwise_ne`: extended multi-prime phase functions,
  sequence families, and MSCS theorems.

## Source correspondence

Corresponds to `Abhishek_MSCS_v7.tex` (Section III):
* Theorem 2 (`Abhishek_MSCS_v7.tex:447-464`): `Papers.arxiv_2305_04698.thm_gen` and
  `Papers.arxiv_2305_04698.thm_gen_pairwise_ne`.
* Remark 2 (`Abhishek_MSCS_v7.tex:560-562`): `Papers.arxiv_2305_04698.remark_1`.
* Theorem 3 (`Abhishek_MSCS_v7.tex:566-568`): `Papers.arxiv_2305_04698.thm_gen_2` and
  `Papers.arxiv_2305_04698.thm_gen_2_of_pairwise_ne`.

## Formalization Notes

* In Theorem 2 (`Abhishek_MSCS_v7.tex:447-464`), the Kronecker induction step requires coprimality
  between $p_{n+1}^{s_{n+1}-1}$ and $\prod_{\alpha=1}^n p_\alpha^{m_\alpha - s_\alpha + 1}$
  (without which the claim fails for $(p_1, p_2) = (2, 2)$, $(m_1, m_2) = (1, 2)$,
  $(s_1, s_2) = (1, 2)$, $\lambda = 2$, as shown in
  `Papers.arxiv_2305_04698.not_isMscs_thmGenCounterSeq`). `Papers.arxiv_2305_04698.thm_gen` makes
  this coprimality condition explicit, covering both pairwise distinct primes
  (`Papers.arxiv_2305_04698.thm_gen_pairwise_ne`) and the $s_\alpha = 1$ Golay case
  (`Papers.arxiv_2305_04698.remark_1`).
* In Theorem 3 (`Abhishek_MSCS_v7.tex:566-568`), the formula, stated sequence length
  $p_{k+1} \prod_{\alpha=1}^k p_\alpha^{m_\alpha}$, Table I (`Abhishek_MSCS_v7.tex:482`), and
  proof (`Abhishek_MSCS_v7.tex:572`) specify $m_{k+1} = 1$ with $\omega_\lambda$-phase coding
  (while `Papers.arxiv_2305_04698.not_isMscs_thmGen2CounterSeqM2` and
  `Papers.arxiv_2305_04698.not_isMscs_thmGen2CounterSeqUnexp` record that $m_{k+1} = 2$ and
  unexponentiated sequences do not form MSCSs). See `README.md#formalization-notes`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_04698

open PaperLib.InformationTheory

/-! ### Private Helpers -/

section PrivateHelpers

private lemma prod_eq_prod_pow_one (k : ℕ) (p : Fin k → ℕ) :
    (∏ α : Fin k, p α) = ∏ α : Fin k, p α ^ 1 :=
  Finset.prod_congr rfl fun α _ ↦ (pow_one (p α)).symm

private lemma radixVecEquiv_one_zero (p : ℕ) [NeZero p] (x : Fin (p ^ 1)) :
    radixVecEquiv p 1 x 0 = x.cast (pow_one p) := by
  ext
  rw [val_radixVecEquiv_apply]
  simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_cast]
  exact Nat.mod_eq_of_lt (x.isLt.trans_eq (pow_one p))

private lemma isMultipleShiftComplementarySet_of_finCast {M M' L L' S S' : ℕ}
    (hM : M' = M) (hL : L' = L) (hS : S' = S)
    {A : Fin M → Fin L → ℂ} {B : Fin M' → Fin L' → ℂ}
    (hA : ComplementarySeq.IsMultipleShiftComplementarySet M L S A)
    (hB : ∀ γ, B γ = A (Fin.cast hM γ) ∘ Fin.cast hL) :
    ComplementarySeq.IsMultipleShiftComplementarySet M' L' S' B := by
  have hB_eq : B = fun γ ↦ A (Fin.cast hM γ) ∘ Fin.cast hL := funext hB
  rw [hB_eq]
  subst hM hL hS
  exact hA

end PrivateHelpers

/-! ### Multi-Prime Parameter Equivalence and Phase Sequences -/

section MultiPrimeDefinitions

/-- Mixed-radix equivalence identifying `Fin (∏ α : Fin k, p α)` with the multi-prime index
space `∀ α : Fin k, Fin (p α)`. -/
@[expose] def multiGammaEquiv (k : ℕ) (p : Fin k → ℕ) [∀ α, NeZero (p α)] :
    Fin (∏ α : Fin k, p α) ≃ (∀ α : Fin k, Fin (p α)) :=
  let hcard : (∏ α : Fin k, p α) = ∏ α : Fin k, p α ^ 1 :=
    Finset.prod_congr rfl fun α _ ↦ (pow_one (p α)).symm
  let unitEquiv : MultivarDom k p (fun _ ↦ 1) ≃ (∀ α : Fin k, Fin (p α)) :=
    { toFun := fun v α ↦ v α 0
      invFun := fun γ α _ ↦ γ α
      left_inv := fun v ↦ funext fun α ↦ funext fun i ↦ (congrArg (v α) (Fin.eq_zero i)).symm
      right_inv := fun _ ↦ rfl }
  ((finCongr hcard).trans (multiBlockEquiv k p (fun _ ↦ 1))).trans unitEquiv

/-- Coordinate evaluation formula for `Papers.arxiv_2305_04698.multiGammaEquiv`. -/
theorem multiGammaEquiv_apply (k : ℕ) (p : Fin k → ℕ) [∀ α, NeZero (p α)]
    (γ : Fin (∏ α : Fin k, p α)) (α : Fin k) :
    multiGammaEquiv k p γ α =
      multiBlockEquiv k p (fun _ ↦ 1)
        (γ.cast (Finset.prod_congr rfl fun β _ ↦ (pow_one (p β)).symm)) α 0 :=
  rfl

/-- Evaluation of `Papers.arxiv_2305_04698.multiGammaEquiv` at `k = 0`. -/
@[simp]
theorem multiGammaEquiv_zero (p : Fin 0 → ℕ) [∀ α, NeZero (p α)]
    (γ : Fin (∏ α : Fin 0, p α)) :
    multiGammaEquiv 0 p γ = fun α ↦ α.elim0 := by
  ext α
  exact α.elim0

/-- Evaluation of `Papers.arxiv_2305_04698.multiGammaEquiv` at `k = 1`. -/
theorem multiGammaEquiv_one (p : Fin 1 → ℕ) [∀ α, NeZero (p α)]
    (γ : Fin (∏ α : Fin 1, p α)) :
    multiGammaEquiv 1 p γ 0 = γ.cast (Fin.prod_univ_one p) := by
  rw [multiGammaEquiv_apply, multiBlockEquiv_one p (fun _ ↦ 1), radixVecEquiv_one_zero]
  ext
  rfl

/-- Mixed-radix decomposition of `Papers.arxiv_2305_04698.multiGammaEquiv` at `k + 1`. -/
@[simp]
theorem multiGammaEquiv_mul_add {k : ℕ} (p : Fin (k + 1) → ℕ) [∀ α, NeZero (p α)]
    (γ_last : Fin (p ⟨k, Nat.lt_succ_self k⟩))
    (γ_init : Fin (∏ α : Fin k, p α.castSucc))
    {hγ : γ_last.val * (∏ α : Fin k, p α.castSucc) + γ_init.val <
      ∏ α : Fin (k + 1), p α} :
    multiGammaEquiv (k + 1) p
        ⟨γ_last.val * (∏ α : Fin k, p α.castSucc) + γ_init.val, hγ⟩ =
      Fin.snoc (α := fun α ↦ Fin (p α))
        (multiGammaEquiv k (fun α ↦ p α.castSucc) γ_init) γ_last := by
  let p_init : Fin k → ℕ := fun α ↦ p α.castSucc
  let p_last : ℕ := p ⟨k, Nat.lt_succ_self k⟩
  let q : Fin (p_last ^ 1) := γ_last.cast (pow_one p_last).symm
  let r : Fin (∏ α : Fin k, p_init α ^ 1) := γ_init.cast (prod_eq_prod_pow_one k p_init)
  have hqr : q.val * (∏ α : Fin k, p_init α ^ 1) + r.val <
      ∏ α : Fin (k + 1), p α ^ 1 := by
    simp only [q, r, Fin.val_cast, ← prod_eq_prod_pow_one]
    exact hγ
  have hcast_eq :
      (⟨γ_last.val * (∏ α : Fin k, p α.castSucc) + γ_init.val, hγ⟩ :
        Fin (∏ α : Fin (k + 1), p α)).cast
          (Finset.prod_congr rfl fun β _ ↦ (pow_one (p β)).symm) =
      ⟨q.val * (∏ α : Fin k, p_init α ^ 1) + r.val, hqr⟩ := by
    ext
    simp only [Fin.val_cast, q, r]
    rw [← prod_eq_prod_pow_one k p_init]
  funext α
  rw [multiGammaEquiv_apply, hcast_eq, multiBlockEquiv_mul_add (k := k) p (fun _ ↦ 1) q r]
  refine Fin.lastCases ?_ ?_ α
  · rw [Fin.snoc_last (α := fun α ↦ Fin 1 → Fin (p α)),
      Fin.snoc_last (α := fun α ↦ Fin (p α)), radixVecEquiv_one_zero]
    apply Fin.ext
    rfl
  · intro α₀
    rw [Fin.snoc_castSucc (α := fun α ↦ Fin 1 → Fin (p α)),
      Fin.snoc_castSucc (α := fun α ↦ Fin (p α))]
    rfl

/-- Single-block multivariable function $f_\alpha : \mathbb{Z}_{p_\alpha}^{m_\alpha} \to
\mathbb{Z}_\lambda$ whose linear form is restricted to tail indices $i \in \{s, \dots, m\}$. -/
@[expose] def multiPrimeBlockFun (p m s lam : ℕ) (hs₁ : 1 ≤ s) (hm : s ≤ m)
    (π : Equiv.Perm (Fin (m - s + 1))) (g : Fin m → ZMod lam) (g₀ : ZMod lam)
    (h : (Fin (s - 1) → Fin p) → ZMod lam) (v : Fin m → Fin p) : ZMod lam :=
  singlePrimeBaseFun p m s lam hs₁ hm π (fun i ↦ if s - 1 ≤ i.val then g i else 0) g₀ h v

/-- Definitional unfolding equation for `Papers.arxiv_2305_04698.multiPrimeBlockFun`. -/
theorem multiPrimeBlockFun_def (p m s lam : ℕ) (hs₁ : 1 ≤ s) (hm : s ≤ m)
    (π : Equiv.Perm (Fin (m - s + 1))) (g : Fin m → ZMod lam) (g₀ : ZMod lam)
    (h : (Fin (s - 1) → Fin p) → ZMod lam) :
    multiPrimeBlockFun p m s lam hs₁ hm π g g₀ h =
      singlePrimeBaseFun p m s lam hs₁ hm π
        (fun i ↦ if s - 1 ≤ i.val then g i else 0) g₀ h :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_04698.multiPrimeBlockFun`. -/
@[simp, grind =]
theorem multiPrimeBlockFun_apply (p m s lam : ℕ) (hs₁ : 1 ≤ s) (hm : s ≤ m)
    (π : Equiv.Perm (Fin (m - s + 1))) (g : Fin m → ZMod lam) (g₀ : ZMod lam)
    (h : (Fin (s - 1) → Fin p) → ZMod lam) (v : Fin m → Fin p) :
    multiPrimeBlockFun p m s lam hs₁ hm π g g₀ h v =
      singlePrimeBaseFun p m s lam hs₁ hm π
        (fun i ↦ if s - 1 ≤ i.val then g i else 0) g₀ h v :=
  rfl

/-- When `s = 1` and `h = 0`, `Papers.arxiv_2305_04698.multiPrimeBlockFun` reduces to
`Papers.arxiv_2305_04698.singlePrimeBaseFun` with unrestricted linear coefficients `g` and
zero prefix term. -/
theorem multiPrimeBlockFun_s_eq_one (p m lam : ℕ) (hs₁ : 1 ≤ 1) (hm : 1 ≤ m)
    (π : Equiv.Perm (Fin (m - 1 + 1))) (g : Fin m → ZMod lam) (g₀ : ZMod lam)
    (h : (Fin (1 - 1) → Fin p) → ZMod lam) (hh : h = 0) (v : Fin m → Fin p) :
    multiPrimeBlockFun p m 1 lam hs₁ hm π g g₀ h v =
      singlePrimeBaseFun p m 1 lam hs₁ hm π g g₀ 0 v := by
  subst hh
  rw [multiPrimeBlockFun_apply]
  simp

/-- Multi-prime phase function $a^{\bm{\gamma}} :
\prod_{\alpha=1}^k \mathbb{Z}_{p_\alpha}^{m_\alpha} \to \mathbb{Z}_\lambda$ summed across the
$k$ prime blocks. -/
@[expose] def multiPrimePhaseFun {k : ℕ} (p m s : Fin k → ℕ) (lam : ℕ) (hs₁ : ∀ α, 1 ≤ s α)
    (hm : ∀ α, s α ≤ m α) (π : ∀ α, Equiv.Perm (Fin (m α - s α + 1)))
    (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin k → ZMod lam)
    (h : ∀ α, (Fin (s α - 1) → Fin (p α)) → ZMod lam)
    (γ : ∀ α, Fin (p α)) (v : MultivarDom k p m) : ZMod lam :=
  ∑ α : Fin k, singlePrimePhaseFun (p α) (m α) (s α) lam (hs₁ α) (hm α) (π α)
    (fun i ↦ if s α - 1 ≤ i.val then g α i else 0) (g₀ α) (h α) (γ α) (v α)

/-- Definitional unfolding equation for `Papers.arxiv_2305_04698.multiPrimePhaseFun`. -/
theorem multiPrimePhaseFun_def {k : ℕ} (p m s : Fin k → ℕ) (lam : ℕ) (hs₁ : ∀ α, 1 ≤ s α)
    (hm : ∀ α, s α ≤ m α) (π : ∀ α, Equiv.Perm (Fin (m α - s α + 1)))
    (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin k → ZMod lam)
    (h : ∀ α, (Fin (s α - 1) → Fin (p α)) → ZMod lam)
    (γ : ∀ α, Fin (p α)) :
    multiPrimePhaseFun p m s lam hs₁ hm π g g₀ h γ = fun v : MultivarDom k p m ↦
      ∑ α : Fin k, singlePrimePhaseFun (p α) (m α) (s α) lam (hs₁ α) (hm α) (π α)
        (fun i ↦ if s α - 1 ≤ i.val then g α i else 0) (g₀ α) (h α) (γ α) (v α) :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_04698.multiPrimePhaseFun`. -/
@[simp, grind =]
theorem multiPrimePhaseFun_apply {k : ℕ} (p m s : Fin k → ℕ) (lam : ℕ) (hs₁ : ∀ α, 1 ≤ s α)
    (hm : ∀ α, s α ≤ m α) (π : ∀ α, Equiv.Perm (Fin (m α - s α + 1)))
    (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin k → ZMod lam)
    (h : ∀ α, (Fin (s α - 1) → Fin (p α)) → ZMod lam)
    (γ : ∀ α, Fin (p α)) (v : MultivarDom k p m) :
    multiPrimePhaseFun p m s lam hs₁ hm π g g₀ h γ v =
      ∑ α : Fin k, singlePrimePhaseFun (p α) (m α) (s α) lam (hs₁ α) (hm α) (π α)
        (fun i ↦ if s α - 1 ≤ i.val then g α i else 0) (g₀ α) (h α) (γ α) (v α) :=
  rfl

/-- Block-splitting identity for `Papers.arxiv_2305_04698.multiPrimePhaseFun` at `k + 1`. -/
theorem multiPrimePhaseFun_succ {k : ℕ} (p m s : Fin (k + 1) → ℕ) (lam : ℕ)
    (hs₁ : ∀ α, 1 ≤ s α) (hm : ∀ α, s α ≤ m α)
    (π : ∀ α, Equiv.Perm (Fin (m α - s α + 1)))
    (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin (k + 1) → ZMod lam)
    (h : ∀ α, (Fin (s α - 1) → Fin (p α)) → ZMod lam)
    (γ : ∀ α, Fin (p α)) (v : MultivarDom (k + 1) p m) :
    multiPrimePhaseFun p m s lam hs₁ hm π g g₀ h γ v =
      multiPrimePhaseFun (fun α ↦ p α.castSucc) (fun α ↦ m α.castSucc)
        (fun α ↦ s α.castSucc) lam (fun α ↦ hs₁ α.castSucc)
        (fun α ↦ hm α.castSucc) (fun α ↦ π α.castSucc) (fun α ↦ g α.castSucc)
        (fun α ↦ g₀ α.castSucc) (fun α ↦ h α.castSucc) (fun α ↦ γ α.castSucc)
        (fun α ↦ v α.castSucc) +
      singlePrimePhaseFun (p ⟨k, Nat.lt_succ_self k⟩) (m ⟨k, Nat.lt_succ_self k⟩)
        (s ⟨k, Nat.lt_succ_self k⟩) lam (hs₁ ⟨k, Nat.lt_succ_self k⟩)
        (hm ⟨k, Nat.lt_succ_self k⟩) (π ⟨k, Nat.lt_succ_self k⟩)
        (fun i ↦
          if s ⟨k, Nat.lt_succ_self k⟩ - 1 ≤ i.val then g ⟨k, Nat.lt_succ_self k⟩ i else 0)
        (g₀ ⟨k, Nat.lt_succ_self k⟩) (h ⟨k, Nat.lt_succ_self k⟩)
        (γ ⟨k, Nat.lt_succ_self k⟩) (v ⟨k, Nat.lt_succ_self k⟩) := by
  rw [multiPrimePhaseFun_apply, Fin.sum_univ_castSucc, multiPrimePhaseFun_apply]
  rfl

/-- Multi-prime phase-coded sequence family $\omega_\lambda^{a^{\bm{\gamma}}}$ of size
$\prod_{\alpha=1}^k p_\alpha$ and length $\prod_{\alpha=1}^k p_\alpha^{m_\alpha}$. -/
@[expose] noncomputable def multiPrimePhaseSeq {k : ℕ} (p m s : Fin k → ℕ) (lam : ℕ)
    [∀ α, NeZero (p α)] [NeZero lam] (hs₁ : ∀ α, 1 ≤ s α) (hm : ∀ α, s α ≤ m α)
    (π : ∀ α, Equiv.Perm (Fin (m α - s α + 1))) (g : ∀ α, Fin (m α) → ZMod lam)
    (g₀ : Fin k → ZMod lam) (h : ∀ α, (Fin (s α - 1) → Fin (p α)) → ZMod lam)
    (γ : Fin (∏ α : Fin k, p α)) : Fin (∏ α : Fin k, p α ^ m α) → ℂ :=
  ComplementarySeq.phaseCode lam
    (multivarSeq lam p m (multiPrimePhaseFun p m s lam hs₁ hm π g g₀ h (multiGammaEquiv k p γ)))

/-- Definitional unfolding equation for `Papers.arxiv_2305_04698.multiPrimePhaseSeq`. -/
theorem multiPrimePhaseSeq_def {k : ℕ} (p m s : Fin k → ℕ) (lam : ℕ)
    [∀ α, NeZero (p α)] [NeZero lam] (hs₁ : ∀ α, 1 ≤ s α) (hm : ∀ α, s α ≤ m α)
    (π : ∀ α, Equiv.Perm (Fin (m α - s α + 1))) (g : ∀ α, Fin (m α) → ZMod lam)
    (g₀ : Fin k → ZMod lam) (h : ∀ α, (Fin (s α - 1) → Fin (p α)) → ZMod lam)
    (γ : Fin (∏ α : Fin k, p α)) :
    multiPrimePhaseSeq p m s lam hs₁ hm π g g₀ h γ =
      ComplementarySeq.phaseCode lam
        (multivarSeq lam p m
          (multiPrimePhaseFun p m s lam hs₁ hm π g g₀ h (multiGammaEquiv k p γ))) :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_04698.multiPrimePhaseSeq`. -/
@[simp, grind =]
theorem multiPrimePhaseSeq_apply {k : ℕ} (p m s : Fin k → ℕ) (lam : ℕ)
    [∀ α, NeZero (p α)] [NeZero lam] (hs₁ : ∀ α, 1 ≤ s α) (hm : ∀ α, s α ≤ m α)
    (π : ∀ α, Equiv.Perm (Fin (m α - s α + 1))) (g : ∀ α, Fin (m α) → ZMod lam)
    (g₀ : Fin k → ZMod lam) (h : ∀ α, (Fin (s α - 1) → Fin (p α)) → ZMod lam)
    (γ : Fin (∏ α : Fin k, p α)) (idx : Fin (∏ α : Fin k, p α ^ m α)) :
    multiPrimePhaseSeq p m s lam hs₁ hm π g g₀ h γ idx =
      ZMod.stdAddChar (N := lam)
        (multiPrimePhaseFun p m s lam hs₁ hm π g g₀ h (multiGammaEquiv k p γ)
          (multiBlockEquiv k p m idx)) := by
  rw [multiPrimePhaseSeq_def, ComplementarySeq.phaseCode_apply, multivarSeq_apply]

/-- When `p α` is prime and `p α ∣ lam` for every block `α`, the sequences in
`Papers.arxiv_2305_04698.multiPrimePhaseSeq` are pairwise distinct. -/
theorem injective_multiPrimePhaseSeq {k : ℕ} (p m s : Fin k → ℕ) (lam : ℕ)
    [∀ α, NeZero (p α)] [NeZero lam]
    (hp : ∀ α, Nat.Prime (p α)) (hdvd : ∀ α, p α ∣ lam)
    (hs₁ : ∀ α, 1 ≤ s α) (hm : ∀ α, s α ≤ m α)
    (π : ∀ α, Equiv.Perm (Fin (m α - s α + 1))) (g : ∀ α, Fin (m α) → ZMod lam)
    (g₀ : Fin k → ZMod lam) (h : ∀ α, (Fin (s α - 1) → Fin (p α)) → ZMod lam) :
    Function.Injective (multiPrimePhaseSeq p m s lam hs₁ hm π g g₀ h) := by
  classical
  intro γ₁ γ₂ hEq
  apply (multiGammaEquiv k p).injective
  funext α
  let g' : Fin (m α) → ZMod lam := fun j ↦ if s α - 1 ≤ j.val then g α j else 0
  let baseOther : ZMod lam :=
    ∑ β ∈ Finset.univ.erase α,
      singlePrimeBaseFun (p β) (m β) (s β) lam (hs₁ β) (hm β) (π β)
        (fun j ↦ if s β - 1 ≤ j.val then g β j else 0) (g₀ β) (h β) (fun _ ↦ 0)
  have hsingle_eq :
      singlePrimePhaseSeq (p α) (m α) (s α) lam (hs₁ α) (hm α) (π α) g' (g₀ α) (h α)
        (multiGammaEquiv k p γ₁ α) =
      singlePrimePhaseSeq (p α) (m α) (s α) lam (hs₁ α) (hm α) (π α) g' (g₀ α) (h α)
        (multiGammaEquiv k p γ₂ α) := by
    ext i
    let v : MultivarDom k p m :=
      Function.update (fun β (_ : Fin (m β)) ↦ (0 : Fin (p β))) α (radixVecEquiv (p α) (m α) i)
    let idx : Fin (∏ β : Fin k, p β ^ m β) := (multiBlockEquiv k p m).symm v
    have hv_idx : multiBlockEquiv k p m idx = v := (multiBlockEquiv k p m).apply_symm_apply v
    have hdecomp : ∀ γ : Fin (∏ β : Fin k, p β),
        multiPrimePhaseSeq p m s lam hs₁ hm π g g₀ h γ idx =
          ZMod.stdAddChar (N := lam) baseOther *
            singlePrimePhaseSeq (p α) (m α) (s α) lam (hs₁ α) (hm α) (π α) g' (g₀ α) (h α)
              (multiGammaEquiv k p γ α) i := by
      intro γ
      rw [multiPrimePhaseSeq_apply, hv_idx, multiPrimePhaseFun_apply,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α)]
      have hvα : v α = radixVecEquiv (p α) (m α) i := Function.update_self α _ _
      have hrest :
          (∑ β ∈ Finset.univ.erase α,
            singlePrimePhaseFun (p β) (m β) (s β) lam (hs₁ β) (hm β) (π β)
              (fun j ↦ if s β - 1 ≤ j.val then g β j else 0) (g₀ β) (h β)
              (multiGammaEquiv k p γ β) (v β)) = baseOther := by
        refine Finset.sum_congr rfl fun β hβ ↦ ?_
        have hne : β ≠ α := (Finset.mem_erase.mp hβ).1
        have hvβ : v β = fun _ ↦ 0 := Function.update_of_ne hne _ _
        rw [hvβ, singlePrimePhaseFun_apply]
        simp
      rw [hvα, hrest, add_comm, AddChar.map_add_eq_mul, ← singlePrimePhaseSeq_apply]
    have hidx := congrFun hEq idx
    rw [hdecomp γ₁, hdecomp γ₂] at hidx
    have hnorm : ‖ZMod.stdAddChar (N := lam) baseOther‖ = 1 :=
      (ZMod.stdAddChar (N := lam)).norm_apply baseOther
    have hne0 : ZMod.stdAddChar (N := lam) baseOther ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    exact mul_left_cancel₀ hne0 hidx
  exact injective_singlePrimePhaseSeq (p α) (m α) (s α) lam (hp α) (hdvd α)
    (hs₁ α) (hm α) (π α) g' (g₀ α) (h α) hsingle_eq

end MultiPrimeDefinitions

/-! ### Multi-Prime MSCS and Golay Complementary Set Theorems -/

section MultiPrimeTheorems

private lemma thm_gen_succ (n : ℕ) :
    ∀ (p m s : Fin (n + 1) → ℕ) (lam : ℕ) [∀ α, NeZero (p α)] [NeZero lam],
      (∀ α, Nat.Prime (p α)) → (∀ α, p α ∣ lam) →
      (hs₁ : ∀ α, 1 ≤ s α) → (hm : ∀ α, s α ≤ m α) →
      (∀ r : ℕ, ∀ hr : r + 1 < n + 1,
        Nat.Coprime (p ⟨r + 1, hr⟩ ^ (s ⟨r + 1, hr⟩ - 1))
          (∏ j : Fin (r + 1),
            p ⟨j.val, by omega⟩ ^ (m ⟨j.val, by omega⟩ - s ⟨j.val, by omega⟩ + 1))) →
      ∀ (π : ∀ α, Equiv.Perm (Fin (m α - s α + 1)))
        (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin (n + 1) → ZMod lam)
        (h : ∀ α, (Fin (s α - 1) → Fin (p α)) → ZMod lam),
      ComplementarySeq.IsMultipleShiftComplementarySet
        (∏ α : Fin (n + 1), p α) (∏ α : Fin (n + 1), p α ^ m α)
        (∏ α : Fin (n + 1), p α ^ (s α - 1))
        (multiPrimePhaseSeq p m s lam hs₁ hm π g g₀ h) := by
  induction n with
  | zero =>
    intro p m s lam _ _ hp hdvd hs₁ hm _ π g g₀ h
    let g' : Fin (m 0) → ZMod lam := fun i ↦ if s 0 - 1 ≤ i.val then g 0 i else 0
    have hsingle := thm_main (p 0) (m 0) (s 0) lam (hp 0) (hdvd 0) (hs₁ 0) (hm 0) (π 0)
      g' (g₀ 0) (h 0)
    have hM : (∏ α : Fin 1, p α) = p 0 := Fin.prod_univ_one p
    have hL : (∏ α : Fin 1, p α ^ m α) = p 0 ^ m 0 := Fin.prod_univ_one (fun α ↦ p α ^ m α)
    have hS : (∏ α : Fin 1, p α ^ (s α - 1)) = p 0 ^ (s 0 - 1) :=
      Fin.prod_univ_one (fun α ↦ p α ^ (s α - 1))
    refine isMultipleShiftComplementarySet_of_finCast hM hL hS hsingle fun γ ↦ ?_
    ext idx
    rw [multiPrimePhaseSeq_apply, Function.comp_apply, singlePrimePhaseSeq_apply,
      multiPrimePhaseFun_apply, Fin.sum_univ_one, multiGammaEquiv_one, multiBlockEquiv_one]
  | succ n ih =>
    intro p m s lam _ _ hp hdvd hs₁ hm hcop π g g₀ h
    let k' : ℕ := n + 1
    let p_init : Fin k' → ℕ := fun α ↦ p α.castSucc
    let m_init : Fin k' → ℕ := fun α ↦ m α.castSucc
    let s_init : Fin k' → ℕ := fun α ↦ s α.castSucc
    let hs₁_init : ∀ α, 1 ≤ s_init α := fun α ↦ hs₁ α.castSucc
    let hm_init : ∀ α, s_init α ≤ m_init α := fun α ↦ hm α.castSucc
    let α_last : Fin (k' + 1) := Fin.last k'
    let p_last : ℕ := p α_last
    let m_last : ℕ := m α_last
    let s_last : ℕ := s α_last
    let g_last : Fin m_last → ZMod lam := fun i ↦ if s_last - 1 ≤ i.val then g α_last i else 0
    let A₁ : Fin p_last → Fin (p_last ^ m_last) → ℂ :=
      singlePrimePhaseSeq p_last m_last s_last lam (hs₁ α_last) (hm α_last) (π α_last)
        g_last (g₀ α_last) (h α_last)
    let A₂ : Fin (∏ α : Fin k', p_init α) → Fin (∏ α : Fin k', p_init α ^ m_init α) → ℂ :=
      multiPrimePhaseSeq p_init m_init s_init lam hs₁_init hm_init
        (fun α ↦ π α.castSucc) (fun α ↦ g α.castSucc) (fun α ↦ g₀ α.castSucc)
        (fun α ↦ h α.castSucc)
    have hA₁ : ComplementarySeq.IsMultipleShiftComplementarySet
        p_last (p_last ^ m_last) (p_last ^ (s_last - 1)) A₁ :=
      thm_main p_last m_last s_last lam (hp α_last) (hdvd α_last) (hs₁ α_last) (hm α_last)
        (π α_last) g_last (g₀ α_last) (h α_last)
    have hcop_init :
        ∀ r : ℕ, ∀ hr : r + 1 < k',
          Nat.Coprime (p_init ⟨r + 1, hr⟩ ^ (s_init ⟨r + 1, hr⟩ - 1))
            (∏ j : Fin (r + 1),
              p_init ⟨j.val, by omega⟩ ^
                (m_init ⟨j.val, by omega⟩ - s_init ⟨j.val, by omega⟩ + 1)) :=
      fun r hr ↦ hcop r (by omega)
    have hA₂ : ComplementarySeq.IsMultipleShiftComplementarySet
        (∏ α : Fin k', p_init α) (∏ α : Fin k', p_init α ^ m_init α)
        (∏ α : Fin k', p_init α ^ (s_init α - 1)) A₂ :=
      ih p_init m_init s_init lam (fun α ↦ hp α.castSucc) (fun α ↦ hdvd α.castSucc)
        hs₁_init hm_init hcop_init (fun α ↦ π α.castSucc) (fun α ↦ g α.castSucc)
        (fun α ↦ g₀ α.castSucc) (fun α ↦ h α.castSucc)
    have hL₂_pos : 0 < ∏ α : Fin k', p_init α ^ m_init α :=
      Finset.prod_pos fun α _ ↦ Nat.pow_pos (hp α.castSucc).pos
    have hdvd_S₂ :
        (∏ α : Fin k', p_init α ^ (s_init α - 1)) ∣ (∏ α : Fin k', p_init α ^ m_init α) := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun α _ ↦ Nat.pow_dvd_pow (p_init α) ?_
      have h1 : 1 ≤ s_init α := hs₁_init α
      have h2 : s_init α ≤ m_init α := hm_init α
      omega
    have hcop_S₁ :
        Nat.Coprime (p_last ^ (s_last - 1))
          ((∏ α : Fin k', p_init α ^ m_init α) / (∏ α : Fin k', p_init α ^ (s_init α - 1))) := by
      have hS₂_pos : 0 < ∏ α : Fin k', p_init α ^ (s_init α - 1) :=
        Finset.prod_pos fun α _ ↦ Nat.pow_pos (hp α.castSucc).pos
      have hL₂_fac :
          (∏ α : Fin k', p_init α ^ m_init α) =
            (∏ α : Fin k', p_init α ^ (s_init α - 1)) *
              (∏ α : Fin k', p_init α ^ (m_init α - s_init α + 1)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun α _ ↦ ?_
        rw [← pow_add]
        congr 1
        have h1 : 1 ≤ s_init α := hs₁_init α
        have h2 : s_init α ≤ m_init α := hm_init α
        omega
      rw [hL₂_fac, Nat.mul_div_cancel_left _ hS₂_pos]
      exact hcop n (Nat.lt_succ_self (n + 1))
    have hkron := ComplementarySeq.isMultipleShiftComplementarySet_kroneckerProd
      hL₂_pos hA₁ hA₂ hdvd_S₂ hcop_S₁
    have hM : (∏ α : Fin (k' + 1), p α) = p_last * ∏ α : Fin k', p_init α :=
      (Fin.prod_univ_castSucc p).trans (mul_comm _ _)
    have hL : (∏ α : Fin (k' + 1), p α ^ m α) =
        p_last ^ m_last * ∏ α : Fin k', p_init α ^ m_init α :=
      (Fin.prod_univ_castSucc (fun α ↦ p α ^ m α)).trans (mul_comm _ _)
    have hS : (∏ α : Fin (k' + 1), p α ^ (s α - 1)) =
        p_last ^ (s_last - 1) * ∏ α : Fin k', p_init α ^ (s_init α - 1) :=
      (Fin.prod_univ_castSucc (fun α ↦ p α ^ (s α - 1))).trans (mul_comm _ _)
    refine isMultipleShiftComplementarySet_of_finCast hM hL hS hkron fun γ ↦ ?_
    let M₂ : ℕ := ∏ α : Fin k', p_init α
    have hM₂_pos : 0 < M₂ := Finset.prod_pos fun α _ ↦ (hp α.castSucc).pos
    let γ' : Fin (p_last * M₂) := Fin.cast hM γ
    let γ₁ : Fin p_last :=
      ⟨γ'.val / M₂, Nat.div_lt_of_lt_mul (mul_comm p_last M₂ ▸ γ'.isLt)⟩
    let γ₂ : Fin M₂ := ⟨γ'.val % M₂, Nat.mod_lt _ hM₂_pos⟩
    have hγ_val : γ₁.val * M₂ + γ₂.val = γ.val := by
      dsimp [γ₁, γ₂, γ']
      rw [mul_comm, Nat.div_add_mod]
    have hγ_lt : γ₁.val * M₂ + γ₂.val < ∏ α : Fin (k' + 1), p α := hγ_val ▸ γ.isLt
    have hγ_lt' : γ₁.val * M₂ + γ₂.val < p_last * M₂ := hγ_val ▸ γ'.isLt
    have hγ_eq : γ = ⟨γ₁.val * M₂ + γ₂.val, hγ_lt⟩ := Fin.ext hγ_val.symm
    have hγ'_eq : Fin.cast hM γ = ⟨γ₁.val * M₂ + γ₂.val, hγ_lt'⟩ := Fin.ext hγ_val.symm
    have hgamma_snoc :
        multiGammaEquiv (k' + 1) p γ =
          Fin.snoc (α := fun α ↦ Fin (p α)) (multiGammaEquiv k' p_init γ₂) γ₁ := by
      rw [hγ_eq]
      exact multiGammaEquiv_mul_add p γ₁ γ₂
    let f₀ : ∀ α : Fin k', (Fin (m_init α) → Fin (p_init α)) → ZMod lam := fun α ↦
      singlePrimePhaseFun (p_init α) (m_init α) (s_init α) lam (hs₁_init α) (hm_init α)
        (π α.castSucc) (fun i ↦ if s_init α - 1 ≤ i.val then g α.castSucc i else 0)
        (g₀ α.castSucc) (h α.castSucc) (multiGammaEquiv k' p_init γ₂ α)
    let f_last : (Fin m_last → Fin p_last) → ZMod lam :=
      singlePrimePhaseFun p_last m_last s_last lam (hs₁ α_last) (hm α_last) (π α_last)
        g_last (g₀ α_last) (h α_last) γ₁
    have hf_split :
        ∀ v : MultivarDom (k' + 1) p m,
          multiPrimePhaseFun p m s lam hs₁ hm π g g₀ h (multiGammaEquiv (k' + 1) p γ) v =
            (∑ α : Fin k', f₀ α (v α.castSucc)) + f_last (v α_last) := by
      intro v
      rw [hgamma_snoc, multiPrimePhaseFun_succ]
      congr 1
      · rw [multiPrimePhaseFun_apply]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Fin.snoc_castSucc (α := fun α ↦ Fin (p α))]
      · change singlePrimePhaseFun p_last m_last s_last lam (hs₁ α_last) (hm α_last)
            (π α_last) g_last (g₀ α_last) (h α_last)
            (Fin.snoc (α := fun α ↦ Fin (p α)) (multiGammaEquiv k' p_init γ₂) γ₁
              (Fin.last k'))
            (v α_last) =
          f_last (v α_last)
        rw [Fin.snoc_last (α := fun α ↦ Fin (p α))]
    rw [multiPrimePhaseSeq_def,
      phaseCode_multivarSeq_snoc_eq_kroneckerProd lam _ hf_split hL,
      hγ'_eq, ComplementarySeq.kroneckerFamily_mul_add]
    rfl

/-- Multi-prime multiple shift complementary set construction: for `k > 0` primes `p α` dividing
`lam`, block lengths `m α`, shift parameters `1 ≤ s α ≤ m α` satisfying the block-coprimality
condition, tail permutations `π α`, linear coefficients `g α`, constants `g₀ α`, and prefix
functions `h α`, `Papers.arxiv_2305_04698.multiPrimePhaseSeq` forms a
`(∏ α, p α, ∏ α, p α ^ m α, ∏ α, p α ^ (s α - 1))`-MSCS. -/
theorem thm_gen {k : ℕ} (p m s : Fin k → ℕ) (lam : ℕ)
    [∀ α, NeZero (p α)] [NeZero lam]
    (hk : 0 < k) (hp : ∀ α, Nat.Prime (p α)) (hdvd : ∀ α, p α ∣ lam)
    (hs₁ : ∀ α, 1 ≤ s α) (hm : ∀ α, s α ≤ m α)
    (hcop : ∀ n : ℕ, ∀ hn : n + 1 < k,
      Nat.Coprime (p ⟨n + 1, hn⟩ ^ (s ⟨n + 1, hn⟩ - 1))
        (∏ j : Fin (n + 1),
          p ⟨j.val, by omega⟩ ^ (m ⟨j.val, by omega⟩ - s ⟨j.val, by omega⟩ + 1)))
    (π : ∀ α, Equiv.Perm (Fin (m α - s α + 1)))
    (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin k → ZMod lam)
    (h : ∀ α, (Fin (s α - 1) → Fin (p α)) → ZMod lam) :
    ComplementarySeq.IsMultipleShiftComplementarySet
      (∏ α : Fin k, p α) (∏ α : Fin k, p α ^ m α) (∏ α : Fin k, p α ^ (s α - 1))
      (multiPrimePhaseSeq p m s lam hs₁ hm π g g₀ h) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact thm_gen_succ n p m s lam hp hdvd hs₁ hm hcop π g g₀ h

/-- Specialization of `Papers.arxiv_2305_04698.thm_gen` to pairwise distinct primes `p α`. -/
theorem thm_gen_pairwise_ne {k : ℕ} (p m s : Fin k → ℕ) (lam : ℕ)
    [∀ α, NeZero (p α)] [NeZero lam]
    (hk : 0 < k) (hp : ∀ α, Nat.Prime (p α))
    (hdistinct : Pairwise (fun α β : Fin k ↦ p α ≠ p β))
    (hdvd : ∀ α, p α ∣ lam) (hs₁ : ∀ α, 1 ≤ s α) (hm : ∀ α, s α ≤ m α)
    (π : ∀ α, Equiv.Perm (Fin (m α - s α + 1)))
    (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin k → ZMod lam)
    (h : ∀ α, (Fin (s α - 1) → Fin (p α)) → ZMod lam) :
    ComplementarySeq.IsMultipleShiftComplementarySet
      (∏ α : Fin k, p α) (∏ α : Fin k, p α ^ m α) (∏ α : Fin k, p α ^ (s α - 1))
      (multiPrimePhaseSeq p m s lam hs₁ hm π g g₀ h) := by
  refine thm_gen p m s lam hk hp hdvd hs₁ hm (fun n hn ↦ ?_) π g g₀ h
  refine Nat.Coprime.prod_right fun j _ ↦ ?_
  have hne_idx : (⟨n + 1, hn⟩ : Fin k) ≠ ⟨j.val, by omega⟩ := by
    intro hEq
    have hv := congrArg Fin.val hEq
    dsimp at hv
    omega
  have hne_p : p ⟨n + 1, hn⟩ ≠ p ⟨j.val, by omega⟩ := hdistinct hne_idx
  have hcop_base : Nat.Coprime (p ⟨n + 1, hn⟩) (p ⟨j.val, by omega⟩) :=
    (Nat.coprime_primes (hp ⟨n + 1, hn⟩) (hp ⟨j.val, by omega⟩)).mpr hne_p
  exact hcop_base.pow (s ⟨n + 1, hn⟩ - 1) (m ⟨j.val, by omega⟩ - s ⟨j.val, by omega⟩ + 1)

/-- Golay complementary set specialization: when `s α = 1` for every block `α` (for arbitrary,
not necessarily distinct primes `p α` dividing `lam`),
`Papers.arxiv_2305_04698.multiPrimePhaseSeq` forms a Golay complementary set. -/
theorem remark_1 {k : ℕ} (p m s : Fin k → ℕ) (lam : ℕ)
    [∀ α, NeZero (p α)] [NeZero lam]
    (hk : 0 < k) (hp : ∀ α, Nat.Prime (p α)) (hdvd : ∀ α, p α ∣ lam)
    (hs₁ : ∀ α, 1 ≤ s α) (hm : ∀ α, s α ≤ m α) (hs_eq : ∀ α, s α = 1)
    (π : ∀ α, Equiv.Perm (Fin (m α - s α + 1)))
    (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin k → ZMod lam)
    (h : ∀ α, (Fin (s α - 1) → Fin (p α)) → ZMod lam) :
    ComplementarySeq.IsGolayComplementarySet
      (multiPrimePhaseSeq p m s lam hs₁ hm π g g₀ h) := by
  have hmscs :
      ComplementarySeq.IsMultipleShiftComplementarySet
        (∏ α : Fin k, p α) (∏ α : Fin k, p α ^ m α) (∏ α : Fin k, p α ^ (s α - 1))
        (multiPrimePhaseSeq p m s lam hs₁ hm π g g₀ h) := by
    refine thm_gen p m s lam hk hp hdvd hs₁ hm (fun n hn ↦ ?_) π g g₀ h
    rw [hs_eq ⟨n + 1, hn⟩, Nat.sub_self, pow_zero]
    exact Nat.coprime_one_left _
  have hS1 : (∏ α : Fin k, p α ^ (s α - 1)) = 1 :=
    Finset.prod_eq_one fun α _ ↦ by rw [hs_eq α, Nat.sub_self, pow_zero]
  rw [hS1] at hmscs
  exact ComplementarySeq.isMultipleShiftComplementarySet_one_iff.mp hmscs

end MultiPrimeTheorems

/-! ### Extended Multi-Prime MSCS Construction -/

section ExtendedMultiPrime

/-- Extended multi-prime phase function $b^{\bm{\gamma}} : \left(\prod_{\alpha=1}^k
\mathbb{Z}_{p_\alpha}^{m_\alpha}\right) \times \mathbb{Z}_{p_{\mathrm{ext}}} \to
\mathbb{Z}_\lambda$ obtained by adding a linear term $g_{\mathrm{ext},1} v_{\mathrm{ext}} +
g_{\mathrm{ext},0}$ in an auxiliary coordinate $v_{\mathrm{ext}} : \mathrm{Fin}\,p_{\mathrm{ext}}$
to the $s_\alpha = 1$ multi-prime phase function. -/
@[expose] def extendedMultiPrimePhaseFun {k : ℕ} (p m : Fin k → ℕ) (p_ext lam : ℕ)
    (hm : ∀ α, 1 ≤ m α) (π : ∀ α, Equiv.Perm (Fin (m α)))
    (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin k → ZMod lam)
    (g_ext₁ g_ext₀ : ZMod lam) (γ : ∀ α, Fin (p α))
    (v : MultivarDom k p m) (v_ext : Fin p_ext) : ZMod lam :=
  multiPrimePhaseFun p m (fun _ ↦ 1) lam (fun _ ↦ le_rfl) hm
      (fun α ↦ Equiv.permCongr (finCongr (by have hma := hm α; omega)) (π α))
      g g₀ (fun _ _ ↦ 0) γ v +
    g_ext₁ * ((v_ext : ℕ) : ZMod lam) + g_ext₀

/-- Definitional unfolding equation for
`Papers.arxiv_2305_04698.extendedMultiPrimePhaseFun`. -/
theorem extendedMultiPrimePhaseFun_def {k : ℕ} (p m : Fin k → ℕ) (p_ext lam : ℕ)
    (hm : ∀ α, 1 ≤ m α) (π : ∀ α, Equiv.Perm (Fin (m α)))
    (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin k → ZMod lam)
    (g_ext₁ g_ext₀ : ZMod lam) (γ : ∀ α, Fin (p α))
    (v : MultivarDom k p m) (v_ext : Fin p_ext) :
    extendedMultiPrimePhaseFun p m p_ext lam hm π g g₀ g_ext₁ g_ext₀ γ v v_ext =
      multiPrimePhaseFun p m (fun _ ↦ 1) lam (fun _ ↦ le_rfl) hm
          (fun α ↦ Equiv.permCongr (finCongr (by have hma := hm α; omega)) (π α))
          g g₀ (fun _ _ ↦ 0) γ v +
        g_ext₁ * ((v_ext : ℕ) : ZMod lam) + g_ext₀ :=
  rfl

/-- Pointwise evaluation formula for
`Papers.arxiv_2305_04698.extendedMultiPrimePhaseFun`. -/
@[simp, grind =]
theorem extendedMultiPrimePhaseFun_apply {k : ℕ} (p m : Fin k → ℕ) (p_ext lam : ℕ)
    (hm : ∀ α, 1 ≤ m α) (π : ∀ α, Equiv.Perm (Fin (m α)))
    (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin k → ZMod lam)
    (g_ext₁ g_ext₀ : ZMod lam) (γ : ∀ α, Fin (p α))
    (v : MultivarDom k p m) (v_ext : Fin p_ext) :
    extendedMultiPrimePhaseFun p m p_ext lam hm π g g₀ g_ext₁ g_ext₀ γ v v_ext =
      multiPrimePhaseFun p m (fun _ ↦ 1) lam (fun _ ↦ le_rfl) hm
          (fun α ↦ Equiv.permCongr (finCongr (by have hma := hm α; omega)) (π α))
          g g₀ (fun _ _ ↦ 0) γ v +
        g_ext₁ * ((v_ext : ℕ) : ZMod lam) + g_ext₀ :=
  rfl

private lemma liftTailCoord_one_permCongr {m : ℕ} (hm : 1 ≤ m) (h : m = m - 1 + 1)
    (π₀ : Equiv.Perm (Fin m)) (r : Fin (m - 1 + 1)) :
    liftTailCoord m 1 le_rfl hm (Equiv.permCongr (finCongr h) π₀ r) =
      π₀ (r.cast h.symm) := by
  ext
  rw [val_liftTailCoord]
  simp

/-- Explicit sum formula for `Papers.arxiv_2305_04698.extendedMultiPrimePhaseFun` eliminating
the `s = 1` index equivalence. -/
theorem extendedMultiPrimePhaseFun_eq_sum {k : ℕ} (p m : Fin k → ℕ) (p_ext lam : ℕ)
    (hm : ∀ α, 1 ≤ m α) (π : ∀ α, Equiv.Perm (Fin (m α)))
    (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin k → ZMod lam)
    (g_ext₁ g_ext₀ : ZMod lam) (γ : ∀ α, Fin (p α))
    (v : MultivarDom k p m) (v_ext : Fin p_ext) :
    extendedMultiPrimePhaseFun p m p_ext lam hm π g g₀ g_ext₁ g_ext₀ γ v v_ext =
      (∑ α : Fin k,
        ((((lam / p α : ℕ) : ZMod lam) *
          ∑ i : Fin (m α - 1),
            ((v α (π α ⟨i.val, by have hma := hm α; omega⟩) : ℕ) : ZMod lam) *
              ((v α (π α ⟨i.val + 1, by have hma := hm α; omega⟩) : ℕ) : ZMod lam)) +
          (∑ i : Fin (m α), g α i * ((v α i : ℕ) : ZMod lam)) +
          g₀ α +
          ((lam / p α : ℕ) : ZMod lam) *
            ((v α (π α ⟨0, hm α⟩) : ℕ) : ZMod lam) * ((γ α : ℕ) : ZMod lam))) +
        g_ext₁ * ((v_ext : ℕ) : ZMod lam) + g_ext₀ := by
  rw [extendedMultiPrimePhaseFun_apply, multiPrimePhaseFun_apply]
  congr 2
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hma : 1 ≤ m α := hm α
  have hm_eq : m α = m α - 1 + 1 := by omega
  rw [singlePrimePhaseFun_apply, singlePrimeBaseFun_apply]
  simp only [liftTailCoord_one_permCongr hma hm_eq (π α), Nat.sub_self, Nat.zero_le, ↓reduceIte,
    add_zero]
  have h0 : ((⟨0, by omega⟩ : Fin (m α - 1 + 1)).cast hm_eq.symm : Fin (m α)) =
      ⟨0, hma⟩ := Fin.ext rfl
  rw [h0]
  rfl

/-- Extended multi-prime phase-coded sequence family $\omega_\lambda^{b^{\bm{\gamma}}}$ of size
$\prod_{\alpha=1}^k p_\alpha$ and length $p_{\mathrm{ext}} \prod_{\alpha=1}^k
p_\alpha^{m_\alpha}$, defined as a Kronecker product with the linear phase sequence on
`Fin p_ext`. -/
@[expose] noncomputable def extendedMultiPrimePhaseSeq {k : ℕ} (p m : Fin k → ℕ)
    (p_ext lam : ℕ) [∀ α, NeZero (p α)] [NeZero lam]
    (hm : ∀ α, 1 ≤ m α) (π : ∀ α, Equiv.Perm (Fin (m α)))
    (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin k → ZMod lam)
    (g_ext₁ g_ext₀ : ZMod lam) (γ : Fin (∏ α : Fin k, p α)) :
    Fin (p_ext * ∏ α : Fin k, p α ^ m α) → ℂ :=
  ComplementarySeq.kroneckerProd
    (ComplementarySeq.phaseCode lam
      (fun v_ext : Fin p_ext ↦ g_ext₁ * ((v_ext : ℕ) : ZMod lam) + g_ext₀))
    (multiPrimePhaseSeq p m (fun _ ↦ 1) lam (fun _ ↦ le_rfl) hm
      (fun α ↦ Equiv.permCongr (finCongr (by have hma := hm α; omega)) (π α))
      g g₀ (fun _ _ ↦ 0) γ)

/-- Definitional unfolding equation for
`Papers.arxiv_2305_04698.extendedMultiPrimePhaseSeq`. -/
theorem extendedMultiPrimePhaseSeq_def {k : ℕ} (p m : Fin k → ℕ)
    (p_ext lam : ℕ) [∀ α, NeZero (p α)] [NeZero lam]
    (hm : ∀ α, 1 ≤ m α) (π : ∀ α, Equiv.Perm (Fin (m α)))
    (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin k → ZMod lam)
    (g_ext₁ g_ext₀ : ZMod lam) (γ : Fin (∏ α : Fin k, p α)) :
    extendedMultiPrimePhaseSeq p m p_ext lam hm π g g₀ g_ext₁ g_ext₀ γ =
      ComplementarySeq.kroneckerProd
        (ComplementarySeq.phaseCode lam
          (fun v_ext : Fin p_ext ↦ g_ext₁ * ((v_ext : ℕ) : ZMod lam) + g_ext₀))
        (multiPrimePhaseSeq p m (fun _ ↦ 1) lam (fun _ ↦ le_rfl) hm
          (fun α ↦ Equiv.permCongr (finCongr (by have hma := hm α; omega)) (π α))
          g g₀ (fun _ _ ↦ 0) γ) :=
  rfl

/-- Pointwise evaluation formula for
`Papers.arxiv_2305_04698.extendedMultiPrimePhaseSeq`. -/
@[simp, grind =]
theorem extendedMultiPrimePhaseSeq_apply {k : ℕ} (p m : Fin k → ℕ)
    (p_ext lam : ℕ) [∀ α, NeZero (p α)] [NeZero lam]
    (hm : ∀ α, 1 ≤ m α) (π : ∀ α, Equiv.Perm (Fin (m α)))
    (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin k → ZMod lam)
    (g_ext₁ g_ext₀ : ZMod lam) (γ : Fin (∏ α : Fin k, p α))
    (idx : Fin (p_ext * ∏ α : Fin k, p α ^ m α)) :
    extendedMultiPrimePhaseSeq p m p_ext lam hm π g g₀ g_ext₁ g_ext₀ γ idx =
      ComplementarySeq.kroneckerProd
        (ComplementarySeq.phaseCode lam
          (fun v_ext : Fin p_ext ↦ g_ext₁ * ((v_ext : ℕ) : ZMod lam) + g_ext₀))
        (multiPrimePhaseSeq p m (fun _ ↦ 1) lam (fun _ ↦ le_rfl) hm
          (fun α ↦ Equiv.permCongr (finCongr (by have hma := hm α; omega)) (π α))
          g g₀ (fun _ _ ↦ 0) γ)
        idx :=
  rfl

/-- Mixed-radix evaluation equating `Papers.arxiv_2305_04698.extendedMultiPrimePhaseSeq` at
`v_ext * (∏ α, p α ^ m α) + idx` to `ZMod.stdAddChar` of
`Papers.arxiv_2305_04698.extendedMultiPrimePhaseFun`. -/
@[grind =]
theorem extendedMultiPrimePhaseSeq_mul_add {k : ℕ} (p m : Fin k → ℕ) (p_ext lam : ℕ)
    [∀ α, NeZero (p α)] [NeZero lam] (hm : ∀ α, 1 ≤ m α)
    (π : ∀ α, Equiv.Perm (Fin (m α))) (g : ∀ α, Fin (m α) → ZMod lam)
    (g₀ : Fin k → ZMod lam) (g_ext₁ g_ext₀ : ZMod lam)
    (γ : Fin (∏ α : Fin k, p α)) (v_ext : Fin p_ext)
    (idx : Fin (∏ α : Fin k, p α ^ m α))
    {hidx : v_ext.val * (∏ α : Fin k, p α ^ m α) + idx.val <
      p_ext * ∏ α : Fin k, p α ^ m α} :
    extendedMultiPrimePhaseSeq p m p_ext lam hm π g g₀ g_ext₁ g_ext₀ γ
        ⟨v_ext.val * (∏ α : Fin k, p α ^ m α) + idx.val, hidx⟩ =
      ZMod.stdAddChar (N := lam)
        (extendedMultiPrimePhaseFun p m p_ext lam hm π g g₀ g_ext₁ g_ext₀
          (multiGammaEquiv k p γ) (multiBlockEquiv k p m idx) v_ext) := by
  rw [extendedMultiPrimePhaseSeq_apply, ComplementarySeq.kroneckerProd_mul_add,
    ComplementarySeq.phaseCode_apply, multiPrimePhaseSeq_apply,
    extendedMultiPrimePhaseFun_apply, mul_comm, ← AddChar.map_add_eq_mul, add_assoc]

/-- When `p α` is prime and `p α ∣ lam` for every block `α`, the sequences in
`Papers.arxiv_2305_04698.extendedMultiPrimePhaseSeq` are pairwise distinct. -/
theorem injective_extendedMultiPrimePhaseSeq {k : ℕ} (p m : Fin k → ℕ)
    (p_ext lam : ℕ) [∀ α, NeZero (p α)] [NeZero p_ext] [NeZero lam]
    (hp : ∀ α, Nat.Prime (p α)) (hdvd : ∀ α, p α ∣ lam)
    (hm : ∀ α, 1 ≤ m α) (π : ∀ α, Equiv.Perm (Fin (m α)))
    (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin k → ZMod lam)
    (g_ext₁ g_ext₀ : ZMod lam) :
    Function.Injective (extendedMultiPrimePhaseSeq p m p_ext lam hm π g g₀ g_ext₁ g_ext₀) := by
  intro γ₁ γ₂ hEq
  let π' : ∀ α, Equiv.Perm (Fin (m α - 1 + 1)) :=
    fun α ↦ Equiv.permCongr (finCongr (by have hma := hm α; omega)) (π α)
  let a_ext : Fin p_ext → ℂ :=
    ComplementarySeq.phaseCode lam
      (fun v_ext : Fin p_ext ↦ g_ext₁ * ((v_ext : ℕ) : ZMod lam) + g_ext₀)
  let A₂ : Fin (∏ α : Fin k, p α) → Fin (∏ α : Fin k, p α ^ m α) → ℂ :=
    multiPrimePhaseSeq p m (fun _ ↦ 1) lam (fun _ ↦ le_rfl) hm π' g g₀ (fun _ _ ↦ 0)
  have hA₂_eq : A₂ γ₁ = A₂ γ₂ := by
    ext idx
    have hp_ext_pos : 0 < p_ext := NeZero.pos p_ext
    have hidx : (0 : Fin p_ext).val * (∏ α : Fin k, p α ^ m α) + idx.val <
        p_ext * ∏ α : Fin k, p α ^ m α := by
      have h1 : 1 * (∏ α : Fin k, p α ^ m α) ≤ p_ext * ∏ α : Fin k, p α ^ m α :=
        Nat.mul_le_mul_right _ hp_ext_pos
      have h2 : idx.val < ∏ α : Fin k, p α ^ m α := idx.isLt
      simp only [Fin.val_zero, zero_mul, zero_add]
      omega
    have hval := congrFun hEq ⟨(0 : Fin p_ext).val * (∏ α : Fin k, p α ^ m α) + idx.val, hidx⟩
    rw [extendedMultiPrimePhaseSeq_apply, extendedMultiPrimePhaseSeq_apply,
      ComplementarySeq.kroneckerProd_mul_add, ComplementarySeq.kroneckerProd_mul_add] at hval
    have hnorm : ‖a_ext 0‖ = 1 := ComplementarySeq.norm_phaseCode lam _ 0
    have hne0 : a_ext 0 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    exact mul_left_cancel₀ hne0 hval
  exact injective_multiPrimePhaseSeq p m (fun _ ↦ 1) lam hp hdvd (fun _ ↦ le_rfl) hm π' g g₀
    (fun _ _ ↦ 0) hA₂_eq

/-- Extended multi-prime MSCS construction: for `k > 0` primes `p α` dividing `lam`, an
additional prime `p_ext` distinct from every `p α`, and block lengths `1 ≤ m α`,
`Papers.arxiv_2305_04698.extendedMultiPrimePhaseSeq` forms a
`(∏ α, p α, p_ext * ∏ α, p α ^ m α, p_ext)`-MSCS. -/
theorem thm_gen_2 {k : ℕ} (p m : Fin k → ℕ) (p_ext lam : ℕ)
    [∀ α, NeZero (p α)] [NeZero lam]
    (hk : 0 < k) (hp : ∀ α, Nat.Prime (p α)) (hp_ext : Nat.Prime p_ext)
    (hdistinct : ∀ α, p_ext ≠ p α) (hdvd : ∀ α, p α ∣ lam)
    (hm : ∀ α, 1 ≤ m α) (π : ∀ α, Equiv.Perm (Fin (m α)))
    (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin k → ZMod lam)
    (g_ext₁ g_ext₀ : ZMod lam) :
    ComplementarySeq.IsMultipleShiftComplementarySet
      (∏ α : Fin k, p α) (p_ext * ∏ α : Fin k, p α ^ m α) p_ext
      (extendedMultiPrimePhaseSeq p m p_ext lam hm π g g₀ g_ext₁ g_ext₀) := by
  let π' : ∀ α, Equiv.Perm (Fin (m α - 1 + 1)) :=
    fun α ↦ Equiv.permCongr (finCongr (by have hma := hm α; omega)) (π α)
  have hgcs :
      ComplementarySeq.IsGolayComplementarySet
        (multiPrimePhaseSeq p m (fun _ ↦ 1) lam (fun _ ↦ le_rfl) hm π' g g₀ (fun _ _ ↦ 0)) :=
    remark_1 p m (fun _ ↦ 1) lam hk hp hdvd (fun _ ↦ le_rfl) hm (fun _ ↦ rfl)
      π' g g₀ (fun _ _ ↦ 0)
  have hp_ext_pos : 0 < p_ext := hp_ext.pos
  have hcop : Nat.Coprime p_ext (∏ α : Fin k, p α ^ m α) :=
    Nat.Coprime.prod_right fun α _ ↦
      ((Nat.coprime_primes hp_ext (hp α)).mpr (hdistinct α)).pow_right (m α)
  exact ComplementarySeq.isMultipleShiftComplementarySet_kroneckerProd_singleton
    hp_ext_pos (prod_pow_pos p m)
    (ComplementarySeq.phaseCode lam
      (fun v_ext : Fin p_ext ↦ g_ext₁ * ((v_ext : ℕ) : ZMod lam) + g_ext₀))
    hgcs hcop

/-- Extended multi-prime MSCS construction indexed by a `(k + 1)`-tuple of pairwise distinct
primes `p : Fin (k + 1) → ℕ` dividing `lam`. -/
theorem thm_gen_2_of_pairwise_ne {k : ℕ} (p : Fin (k + 1) → ℕ) (m : Fin k → ℕ) (lam : ℕ)
    [∀ α, NeZero (p α)] [NeZero lam]
    (hk : 0 < k) (hp : ∀ α, Nat.Prime (p α))
    (hdistinct : Pairwise (fun α β : Fin (k + 1) ↦ p α ≠ p β))
    (hdvd : ∀ α, p α ∣ lam) (hm : ∀ α, 1 ≤ m α) (π : ∀ α, Equiv.Perm (Fin (m α)))
    (g : ∀ α, Fin (m α) → ZMod lam) (g₀ : Fin k → ZMod lam)
    (g_ext₁ g_ext₀ : ZMod lam) :
    ComplementarySeq.IsMultipleShiftComplementarySet
      (∏ α : Fin k, p α.castSucc)
      (p ⟨k, Nat.lt_succ_self k⟩ * ∏ α : Fin k, p α.castSucc ^ m α)
      (p ⟨k, Nat.lt_succ_self k⟩)
      (extendedMultiPrimePhaseSeq (fun α ↦ p α.castSucc) m (p ⟨k, Nat.lt_succ_self k⟩) lam
        hm π g g₀ g_ext₁ g_ext₀) := by
  refine thm_gen_2 (fun α ↦ p α.castSucc) m (p ⟨k, Nat.lt_succ_self k⟩) lam
    hk (fun α ↦ hp α.castSucc) (hp ⟨k, Nat.lt_succ_self k⟩) (fun α ↦ ?_)
    (fun α ↦ hdvd α.castSucc) hm π g g₀ g_ext₁ g_ext₀
  refine hdistinct ?_
  intro hEq
  have hv := congrArg Fin.val hEq
  simp at hv
  omega

end ExtendedMultiPrime

end Papers.arxiv_2305_04698
