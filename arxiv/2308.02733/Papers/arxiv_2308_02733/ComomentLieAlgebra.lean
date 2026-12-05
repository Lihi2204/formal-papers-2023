module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. Burby, "Variable-moment fluid
   closures with Hamiltonian structure", arXiv:2308.02733 (v1),
   https://arxiv.org/abs/2308.02733. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02733.ComomentEmbeddings
public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Algebra.Lie.Quotient
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# Truncated Fluid Comoment Lie Algebra, Theorem 2, and Remark 1 Non-Closure

This module formalizes the Lie-algebraic structure on truncated smooth fluid comoment vectors
$\mathcal{C}_1^{m_0}$ from Section 4 of J. W. Burby, *Variable-moment fluid closures with
Hamiltonian structure* (`arXiv:2308.02733v1`), proving Theorem 2 (`\label{moment_LA_thm}`) via the
vanishing-order Lie ideals $\mathcal{I}_{m_0} \triangleleft C_{\mathfrak{s}}(P)$, the exact
monomial bracket Eq. `\eqref{monomial_bracket}`, and the quotient Lie isomorphism
$C_{\mathfrak{s}}(P) / \mathcal{I}_{m_0} \simeq_{\mathrm{Lie}} \mathcal{C}_1^{m_0}$, together with
Remark 1 and degree-$0$ non-closure. All theorems are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.02733».vanishingOrderIdeal`,
  `Papers.«arxiv-2308.02733».quotientIsostaticLinearEquiv`: the vanishing-order Lie ideals
  $\mathcal{I}_\ell \triangleleft C_{\mathfrak{s}}(P)$ and canonical linear isomorphism
  $C_{\mathfrak{s}}(P) / \mathcal{I}_{m_0} \simeq_{\mathbb{R}} \mathcal{C}_1^{m_0}$.
* `Papers.«arxiv-2308.02733».schoutenPairComoment`,
  `Papers.«arxiv-2308.02733».homogMomPoly_bracket`,
  `Papers.«arxiv-2308.02733».homogMomPoly_truncated_bracket`: the degree-$(k_1 + k_2 - 1)$
  symmetrized Schouten concomitant and the exact / truncated monomial brackets
  Eq. `\eqref{monomial_bracket}`.
* `Papers.«arxiv-2308.02733».comomentBracket`,
  `Papers.«arxiv-2308.02733».theorem2_comoment_jacobi`,
  `Papers.«arxiv-2308.02733».momTaylorExtractLieHom`,
  `Papers.«arxiv-2308.02733».quotientIsostaticLieEquiv`: Theorem 2 establishing the `LieRing`
  and `LieAlgebra ℝ` structures on $\mathcal{C}_1^{m_0}$ under Eq. `\eqref{s_bracket}`, the
  Lie homomorphism $\Pi_{m_0}$, and the quotient Lie isomorphism
  $C_{\mathfrak{s}}(P) / \mathcal{I}_{m_0} \simeq_{\mathrm{Lie}} \mathcal{C}_1^{m_0}$.
* `Papers.«arxiv-2308.02733».untruncatedSchouten_not_closed`,
  `Papers.«arxiv-2308.02733».momPolyFromZero_not_quotient_by_vanishing`: Remark 1 non-closure of
  $\mathcal{C}_1^{m_0}$ under the untruncated Schouten concomitant for $m_0 \ge 2$ and failure of
  degree-$0$ comoments $\mathcal{C}_0^{m_0}$ to inherit a quotient Lie bracket.

## Source correspondence

* Section 4 (`\label{sec:PB}`, lines 372–425): Theorem 2 (`\label{moment_LA_thm}`),
  Eq. `\eqref{s_bracket}`, Remark 1 non-closure, degree-$0$ non-closure, ideals
  $\mathcal{I}_\ell \triangleleft C_{\mathfrak{s}}(P)$, and Eq. `\eqref{monomial_bracket}`.
* Section 5 (lines 490–493): Lie homomorphism property of $\Pi_{m_0}$.
-/

public section

namespace Papers.arxiv_2308_02733

open Finset Function
open scoped ContDiff Manifold

/-! ### Vanishing-Order Lie Ideals $\mathcal{I}_\ell \triangleleft C_{\mathfrak{s}}(P)$ -/

private theorem momIteratedPartial_mul_eq_zero_of_orders {N : ℕ} :
    ∀ (k : ℕ) {f g : PhaseSpace N → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ∀ (q : ConfigSpace N),
        (∀ a b : ℕ, a + b ≤ k →
          (∀ α : Fin a → Fin N, momIteratedPartial a f α (q, 0) = 0) ∨
          (∀ β : Fin b → Fin N, momIteratedPartial b g β (q, 0) = 0)) →
        ∀ idx : Fin k → Fin N, momIteratedPartial k (fun w ↦ f w * g w) idx (q, 0) = 0
  | 0, f, g, _, _, q, hord, idx => by
      rw [momIteratedPartial_zero]
      rcases hord 0 0 le_rfl with hf0 | hg0
      · have h := hf0 default
        rw [momIteratedPartial_zero] at h
        exact mul_eq_zero_of_left h (g (q, 0))
      · have h := hg0 default
        rw [momIteratedPartial_zero] at h
        exact mul_eq_zero_of_right (f (q, 0)) h
  | k + 1, f, g, hf, hg, q, hord, idx => by
      have hprod : (fun w ↦ partialP (fun u ↦ f u * g u) w (idx 0)) =
          fun w ↦ partialP f w (idx 0) * g w + f w * partialP g w (idx 0) := by
        funext w; change fderiv ℝ (f * g) w (0, Pi.single (idx 0) 1) = _
        rw [fderiv_mul (hf.differentiable (by simp) w) (hg.differentiable (by simp) w),
          add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← partialP_eq,
          ← partialP_eq]
        ring
      have hdf : ContDiff ℝ ∞ (fun w ↦ partialP f w (idx 0)) :=
        contDiff_fderiv_const hf (0, Pi.single (idx 0) 1)
      have hdg : ContDiff ℝ ∞ (fun w ↦ partialP g w (idx 0)) :=
        contDiff_fderiv_const hg (0, Pi.single (idx 0) 1)
      rw [momIteratedPartial_succ, hprod,
        momIteratedPartial_add k (hdf.mul hg) (hf.mul hdg) (idx ∘ Fin.succ) (q, 0)]
      have h1 : momIteratedPartial k (fun w ↦ partialP f w (idx 0) * g w)
          (idx ∘ Fin.succ) (q, 0) = 0 := by
        refine momIteratedPartial_mul_eq_zero_of_orders k hdf hg q ?_ (idx ∘ Fin.succ)
        intro a b hab
        rcases hord (a + 1) b (by omega) with hfa | hgb
        · left; intro α
          have h := hfa (Fin.cons (idx 0) α)
          simpa [momIteratedPartial_succ] using h
        · exact Or.inr hgb
      have h2 : momIteratedPartial k (fun w ↦ f w * partialP g w (idx 0))
          (idx ∘ Fin.succ) (q, 0) = 0 := by
        refine momIteratedPartial_mul_eq_zero_of_orders k hf hdg q ?_ (idx ∘ Fin.succ)
        intro a b hab
        rcases hord a (b + 1) (by omega) with hfa | hgb
        · exact Or.inl hfa
        · right; intro β
          have h := hgb (Fin.cons (idx 0) β)
          simpa [momIteratedPartial_succ] using h
      rw [h1, h2, add_zero]

theorem vanishingOrder_lie_mem {N ℓ : ℕ} (s r : isostaticPhaseSubalgebra N)
    (hr : ∀ k ≤ ℓ, ∀ (idx : Fin k → Fin N) (q : ConfigSpace N),
      momIteratedPartial k r.1 idx (q, 0) = 0) :
    ∀ k ≤ ℓ, ∀ (idx : Fin k → Fin N) (q : ConfigSpace N),
      momIteratedPartial k (⁅s, r⁆ : isostaticPhaseSubalgebra N).1 idx (q, 0) = 0 := by
  intro k hk idx q
  have hcoe : ((⁅s, r⁆ : isostaticPhaseSubalgebra N).1 : PhaseSpace N → ℝ) =
      fun w ↦ (∑ i : Fin N, partialQ s.1 w i * partialP r.1 w i) -
        (∑ i : Fin N, partialQ r.1 w i * partialP s.1 w i) := by
    funext w; change canonicalPoissonBracket s.1 r.1 w = _
    rw [canonicalPoissonBracket_apply, pairing_eq_sum, pairing_eq_sum]
  rw [hcoe, momIteratedPartial_sub k
    (ContDiff.sum fun i _ ↦ (s.1.contDiff_partialQ_apply i).mul (r.1.contDiff_partialP_apply i))
    (ContDiff.sum fun i _ ↦ (r.1.contDiff_partialQ_apply i).mul (s.1.contDiff_partialP_apply i)),
    momIteratedPartial_finset_sum Finset.univ k
      (fun i _ ↦ (s.1.contDiff_partialQ_apply i).mul (r.1.contDiff_partialP_apply i)),
    momIteratedPartial_finset_sum Finset.univ k
      (fun i _ ↦ (r.1.contDiff_partialQ_apply i).mul (s.1.contDiff_partialP_apply i))]
  have hsum1 (i : Fin N) :
      momIteratedPartial k (fun w ↦ partialQ s.1 w i * partialP r.1 w i) idx (q, 0) = 0 := by
    refine momIteratedPartial_mul_eq_zero_of_orders k
      (s.1.contDiff_partialQ_apply i) (r.1.contDiff_partialP_apply i) q ?_ idx
    intro a b hab
    by_cases hb : b < ℓ
    · right; intro β
      have h := hr (b + 1) (by omega) (Fin.cons i β) q
      simpa [momIteratedPartial_succ] using h
    · have ha0 : a = 0 := by omega
      subst ha0; left; intro _
      rw [momIteratedPartial_zero]
      exact congrFun (partialQ_zeroSection_of_vanish s.2 q) i
  have hsum2 (i : Fin N) :
      momIteratedPartial k (fun w ↦ partialQ r.1 w i * partialP s.1 w i) idx (q, 0) = 0 := by
    refine momIteratedPartial_mul_eq_zero_of_orders k
      (r.1.contDiff_partialQ_apply i) (s.1.contDiff_partialP_apply i) q ?_ idx
    intro a b hab
    left; intro α
    rw [momIteratedPartial_partialQ_comm a r.1.smooth i α (q, 0)]
    let φ : PhaseSpaceFunc N := PhaseSpaceFunc.ofContDiff (momIteratedPartial a r.1 α)
      (contDiff_momIteratedPartial a r.1.smooth α)
    exact congrFun (partialQ_zeroSection_of_vanish (s := φ) (fun q' ↦ hr a (by omega) α q') q) i
  simp [hsum1, hsum2]

/-- The vanishing-order Lie ideal $\mathcal{I}_\ell \subset C_{\mathfrak{s}}(P)$ consisting of
smooth isostatic phase-space functions whose momentum derivatives of order $k \le \ell$ all vanish
along the zero section $p = 0$. -/
noncomputable def vanishingOrderIdeal (N ℓ : ℕ) : LieIdeal ℝ (isostaticPhaseSubalgebra N) where
  carrier := {r | ∀ k ≤ ℓ, ∀ (idx : Fin k → Fin N) (q : ConfigSpace N),
    momIteratedPartial k r.1 idx (q, 0) = 0}
  zero_mem' k _ idx q := momIteratedPartial_zero_fn k idx (q, 0)
  add_mem' {r₁ r₂} h₁ h₂ k hk idx q := by
    change momIteratedPartial k (fun w ↦ r₁.1 w + r₂.1 w) idx (q, 0) = 0
    rw [momIteratedPartial_add k r₁.1.smooth r₂.1.smooth, h₁ k hk idx q, h₂ k hk idx q, add_zero]
  smul_mem' c {r} hr k hk idx q := by
    change momIteratedPartial k (fun w ↦ c * r.1 w) idx (q, 0) = 0
    rw [momIteratedPartial_smul k c r.1.smooth, hr k hk idx q, mul_zero]
  lie_mem {s r} hr := vanishingOrder_lie_mem s r hr

@[simp]
theorem mem_vanishingOrderIdeal_iff {N ℓ : ℕ} (r : isostaticPhaseSubalgebra N) :
    r ∈ vanishingOrderIdeal N ℓ ↔
      ∀ k ≤ ℓ, ∀ (idx : Fin k → Fin N) (q : ConfigSpace N),
        momIteratedPartial k r.1 idx (q, 0) = 0 := by rfl

theorem ker_momTaylorExtract (N m₀ : ℕ) :
    LinearMap.ker (momTaylorExtract (N := N) m₀) = (vanishingOrderIdeal N m₀).toSubmodule := by
  ext s
  simp only [LinearMap.mem_ker, SmoothComomentVec.ext_iff, momTaylorExtract_apply,
    SmoothComomentVec.zero_apply, SmoothComoment.zero_apply, LieSubmodule.mem_toSubmodule,
    mem_vanishingOrderIdeal_iff]
  constructor
  · intro hs k hk idx q
    by_cases hk0 : k = 0
    · subst hk0; rw [momIteratedPartial_zero]; exact s.2 q
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hfac : (k.factorial : ℝ)⁻¹ ≠ 0 :=
        inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      exact (mul_eq_zero.mp (hs ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk⟩⟩ idx q)).resolve_left hfac
  · intro hs k idx q
    rw [hs k.1 (Finset.mem_Icc.mp k.2).2 idx q, mul_zero]

theorem sub_momPolyEmbed_momTaylorExtract_mem_ideal {N : ℕ} (m₀ : ℕ)
    (s : isostaticPhaseSubalgebra N) :
    s - momPolyEmbedIsostatic m₀ (momTaylorExtract m₀ s) ∈ vanishingOrderIdeal N m₀ := by
  rw [← LieSubmodule.mem_toSubmodule, ← ker_momTaylorExtract, LinearMap.mem_ker, map_sub,
    momTaylorExtract_momPolyEmbed, sub_self]

/-- Canonical linear isomorphism $C_{\mathfrak{s}}(P) / \mathcal{I}_{m_0} \simeqₗ[\mathbb{R}]
\mathcal{C}_1^{m_0}$ induced by $\Pi_{m_0}$ and its section $I_1^{m_0}$. -/
noncomputable def quotientIsostaticLinearEquiv {N : ℕ} (m₀ : ℕ) :
    (isostaticPhaseSubalgebra N ⧸ vanishingOrderIdeal N m₀) ≃ₗ[ℝ]
      SmoothComomentVec N 1 m₀ :=
  LinearEquiv.ofLinearMap
    ((vanishingOrderIdeal N m₀).toSubmodule.liftQ (momTaylorExtract m₀)
      (by rw [ker_momTaylorExtract]))
    ((vanishingOrderIdeal N m₀).toSubmodule.mkQ.comp (momPolyEmbedIsostatic m₀))
    (LinearMap.ext fun C ↦ momTaylorExtract_momPolyEmbed m₀ C)
    (Submodule.linearMap_qext _ (LinearMap.ext fun s ↦ by
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
        LinearMap.id_apply]
      rw [eq_comm, Submodule.Quotient.eq]
      exact sub_momPolyEmbed_momTaylorExtract_mem_ideal m₀ s))

/-! ### Schouten Concomitant, Monomial Bracket, and Theorem 2 -/

/-- Append a trailing index $I$ to a multi-index of length $k_2 - 1$ ($k_2 \ge 1$). -/
def snocCastIdx {N k₂ : ℕ} (hk₂ : 1 ≤ k₂) (b' : Fin (k₂ - 1) → Fin N) (I : Fin N) :
    Fin k₂ → Fin N :=
  Fin.snoc (α := fun _ ↦ Fin N) b' I ∘ Fin.cast (Nat.sub_add_cancel hk₂).symm

@[simp]
theorem snocCastIdx_apply {N k₂ : ℕ} (hk₂ : 1 ≤ k₂) (b' : Fin (k₂ - 1) → Fin N) (I : Fin N)
    (a : Fin k₂) :
    snocCastIdx hk₂ b' I a =
      Fin.snoc (α := fun _ ↦ Fin N) b' I (Fin.cast (Nat.sub_add_cancel hk₂).symm a) := by rfl

private theorem apply_snocCastIdx_eq_cons {N k₂ : ℕ} (hk₂ : 1 ≤ k₂) (C : SmoothComoment N k₂)
    (b' : Fin (k₂ - 1) → Fin N) (I : Fin N) (q : ConfigSpace N) :
    C (snocCastIdx hk₂ b' I) q =
      C (Fin.cons I b' ∘ Fin.cast (Nat.sub_add_cancel hk₂).symm) q := by
  obtain ⟨m, rfl⟩ : ∃ m, k₂ = m + 1 := ⟨k₂ - 1, (Nat.sub_add_cancel hk₂).symm⟩
  let b'' : Fin m → Fin N := b'
  have hsnoc : snocCastIdx hk₂ b' I = Fin.snoc (α := fun _ ↦ Fin N) b'' I := by
    funext a; rw [snocCastIdx_apply]; rfl
  have hcons : Fin.cons I b' ∘ Fin.cast (Nat.sub_add_cancel hk₂).symm = Fin.cons I b'' := rfl
  rw [hsnoc, hcons]
  let cyc : Equiv.Perm (Fin (m + 1)) := (Fin.last m).cycleRange.symm
  have hrel : Fin.snoc (α := fun _ ↦ Fin N) b'' I ∘ cyc = Fin.cons I b'' := by
    funext a; refine Fin.cases ?_ ?_ a
    · change Fin.snoc (α := fun _ ↦ Fin N) b'' I ((Fin.last m).cycleRange.symm 0) = I
      have h0 : (Fin.last m).cycleRange.symm 0 = Fin.last m :=
        (Fin.last m).cycleRange.symm_apply_eq.mpr (Fin.cycleRange_self (Fin.last m)).symm
      rw [h0, Fin.snoc_last]
    · intro j
      change Fin.snoc (α := fun _ ↦ Fin N) b'' I ((Fin.last m).cycleRange.symm j.succ) = b'' j
      have hsucc : (Fin.last m).succAbove j = j.castSucc :=
        Fin.succAbove_of_castSucc_lt (Fin.last m) j (Fin.castSucc_lt_last j)
      have hj : (Fin.last m).cycleRange.symm j.succ = j.castSucc := by
        rw [(Fin.last m).cycleRange.symm_apply_eq, ← hsucc]
        exact (Fin.cycleRange_succAbove (Fin.last m) j).symm
      rw [hj, Fin.snoc_castSucc]
  rw [← hrel]; exact (congrFun (C.symm cyc _) q).symm

/-- Unsymmetrized Schouten concomitant tensor field of $C_1 \in \mathcal{C}_{k_1}^{k_1}$ and
$C_2 \in \mathcal{C}_{k_2}^{k_2}$ ($k_1, k_2 \ge 1$). -/
noncomputable def rawSchoutenPairField {N k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (C₁ : SmoothComoment N k₁) (C₂ : SmoothComoment N k₂) :
    TensorField N (k₁ + k₂ - 1) :=
  fun idx q ↦
    let idx12 : Fin (k₁ + (k₂ - 1)) → Fin N :=
      idx ∘ Fin.cast (by omega : k₁ + (k₂ - 1) = k₁ + k₂ - 1)
    let idx21 : Fin (k₂ + (k₁ - 1)) → Fin N :=
      idx ∘ Fin.cast (by omega : k₂ + (k₁ - 1) = k₁ + k₂ - 1)
    (k₂ : ℝ) * (∑ I : Fin N,
        spatialPartial I (C₁ (splitIdxLeft idx12)) q *
          C₂ (snocCastIdx hk₂ (splitIdxRight idx12) I) q) -
      (k₁ : ℝ) * (∑ I : Fin N,
        spatialPartial I (C₂ (splitIdxLeft idx21)) q *
          C₁ (snocCastIdx hk₁ (splitIdxRight idx21) I) q)

theorem rawSchoutenPairField_apply {N k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (C₁ : SmoothComoment N k₁) (C₂ : SmoothComoment N k₂)
    (idx : Fin (k₁ + k₂ - 1) → Fin N) (q : ConfigSpace N) :
    rawSchoutenPairField hk₁ hk₂ C₁ C₂ idx q =
      (k₂ : ℝ) * (∑ I : Fin N,
          spatialPartial I
            (C₁ (splitIdxLeft (idx ∘ Fin.cast (by omega : k₁ + (k₂ - 1) = k₁ + k₂ - 1)))) q *
            C₂ (snocCastIdx hk₂
              (splitIdxRight (idx ∘ Fin.cast (by omega : k₁ + (k₂ - 1) = k₁ + k₂ - 1))) I) q) -
        (k₁ : ℝ) * (∑ I : Fin N,
          spatialPartial I
            (C₂ (splitIdxLeft (idx ∘ Fin.cast (by omega : k₂ + (k₁ - 1) = k₁ + k₂ - 1)))) q *
            C₁ (snocCastIdx hk₁
              (splitIdxRight (idx ∘ Fin.cast (by omega : k₂ + (k₁ - 1) = k₁ + k₂ - 1))) I) q) := by
  rfl

theorem contDiff_rawSchoutenPairField {N k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (C₁ : SmoothComoment N k₁) (C₂ : SmoothComoment N k₂)
    (idx : Fin (k₁ + k₂ - 1) → Fin N) :
    ContDiff ℝ ∞ (rawSchoutenPairField hk₁ hk₂ C₁ C₂ idx) := by
  have hfun : rawSchoutenPairField hk₁ hk₂ C₁ C₂ idx = fun q ↦
      (k₂ : ℝ) * (∑ I : Fin N,
          spatialPartial I
            (C₁ (splitIdxLeft (idx ∘ Fin.cast (by omega : k₁ + (k₂ - 1) = k₁ + k₂ - 1)))) q *
            C₂ (snocCastIdx hk₂
              (splitIdxRight (idx ∘ Fin.cast (by omega : k₁ + (k₂ - 1) = k₁ + k₂ - 1))) I) q) -
        (k₁ : ℝ) * (∑ I : Fin N,
          spatialPartial I
            (C₂ (splitIdxLeft (idx ∘ Fin.cast (by omega : k₂ + (k₁ - 1) = k₁ + k₂ - 1)))) q *
            C₁ (snocCastIdx hk₁
              (splitIdxRight (idx ∘ Fin.cast (by omega : k₂ + (k₁ - 1) = k₁ + k₂ - 1))) I) q) :=
    funext fun q ↦ rawSchoutenPairField_apply hk₁ hk₂ C₁ C₂ idx q
  rw [hfun]
  exact (contDiff_const.mul (ContDiff.sum fun I _ ↦
    (contDiff_fderiv_const (C₁.contDiff _) (Pi.single I 1)).mul (C₂.contDiff _))).sub
    (contDiff_const.mul (ContDiff.sum fun I _ ↦
      (contDiff_fderiv_const (C₂.contDiff _) (Pi.single I 1)).mul (C₁.contDiff _)))

/-- The degree-$(k_1 + k_2 - 1)$ symmetric Schouten concomitant of two homogeneous smooth
comoments $C_1 \in \mathcal{C}_{k_1}^{k_1}$ and $C_2 \in \mathcal{C}_{k_2}^{k_2}$
($k_1, k_2 \ge 1$), matching the summand of Eq. `\eqref{s_bracket}` and
Eq. `\eqref{monomial_bracket}`. -/
noncomputable def schoutenPairComoment {N k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (C₁ : SmoothComoment N k₁) (C₂ : SmoothComoment N k₂) :
    SmoothComoment N (k₁ + k₂ - 1) where
  val := symmetrizeTensorField (rawSchoutenPairField hk₁ hk₂ C₁ C₂)
  isSymmetric := isSymmetricTensor_symmetrizeTensorField _
  smooth idx := (contDiff_const (c := ((k₁ + k₂ - 1).factorial : ℝ)⁻¹)).mul
    (ContDiff.sum fun σ _ ↦ contDiff_rawSchoutenPairField hk₁ hk₂ C₁ C₂ (idx ∘ σ))

@[simp]
theorem schoutenPairComoment_apply {N k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (C₁ : SmoothComoment N k₁) (C₂ : SmoothComoment N k₂)
    (idx : Fin (k₁ + k₂ - 1) → Fin N) (q : ConfigSpace N) :
    schoutenPairComoment hk₁ hk₂ C₁ C₂ idx q =
      symmetrizeTensorField (rawSchoutenPairField hk₁ hk₂ C₁ C₂) idx q := by rfl

private theorem sum_monomialP_symmetrizeTensorField {N k : ℕ} (T : TensorField N k)
    (z : PhaseSpace N) :
    (∑ idx : Fin k → Fin N, monomialP k idx z * symmetrizeTensorField T idx z.1) =
      ∑ idx : Fin k → Fin N, monomialP k idx z * T idx z.1 := by
  simp only [symmetrizeTensorField_apply]
  have hpull :
      (∑ idx : Fin k → Fin N,
          monomialP k idx z *
            ((k.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), T (idx ∘ σ) z.1)) =
        (k.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k),
          ∑ idx : Fin k → Fin N, monomialP k idx z * T (idx ∘ σ) z.1 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun idx _ ↦ by ring
  rw [hpull]
  have hperm (σ : Equiv.Perm (Fin k)) :
      (∑ idx : Fin k → Fin N, monomialP k idx z * T (idx ∘ σ) z.1) =
        ∑ idx : Fin k → Fin N, monomialP k idx z * T idx z.1 := by
    let e : (Fin k → Fin N) ≃ (Fin k → Fin N) := Equiv.arrowCongr σ (Equiv.refl (Fin N))
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hm : monomialP k (e idx) z = monomialP k idx z := by
      simp only [monomialP_apply]
      exact Equiv.prod_comp σ.symm (fun a ↦ z.2 (idx a))
    have ht : (e idx) ∘ σ = idx := funext fun a ↦ congrArg idx (σ.symm_apply_apply a)
    rw [hm, ht]
  simp_rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

private def splitMultiIdxEquiv (N k₁ m₂ : ℕ) :
    (Fin (k₁ + m₂) → Fin N) ≃ (Fin k₁ → Fin N) × (Fin m₂ → Fin N) where
  toFun idx := (splitIdxLeft idx, splitIdxRight idx)
  invFun p u := finSumFinEquiv.symm u |>.elim p.1 p.2
  left_inv idx := by
    funext u
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective u
    rcases s with i | j <;> simp [splitIdxLeft_apply, splitIdxRight_apply]
  right_inv p := by ext i <;> simp [splitIdxLeft_apply, splitIdxRight_apply]

private theorem sum_partialQ_mul_partialP_homog {N k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂)
    (C₁ : SmoothComoment N k₁) (C₂ : SmoothComoment N k₂) (z : PhaseSpace N) :
    (∑ I : Fin N, partialQ (homogMomPoly C₁) z I * partialP (homogMomPoly C₂) z I) =
      ∑ idx : Fin (k₁ + k₂ - 1) → Fin N,
        monomialP (k₁ + k₂ - 1) idx z *
          ((k₂ : ℝ) * ∑ I : Fin N,
            spatialPartial I
              (C₁ (splitIdxLeft (idx ∘ Fin.cast (by omega : k₁ + (k₂ - 1) = k₁ + k₂ - 1)))) z.1 *
              C₂ (snocCastIdx hk₂
                (splitIdxRight (idx ∘ Fin.cast (by omega : k₁ + (k₂ - 1) = k₁ + k₂ - 1))) I)
                z.1) := by
  obtain ⟨m₂, rfl⟩ : ∃ m₂, k₂ = m₂ + 1 := ⟨k₂ - 1, (Nat.sub_add_cancel hk₂).symm⟩
  have hlen : k₁ + m₂ = k₁ + (m₂ + 1) - 1 := by omega
  simp_rw [partialQ_homogMomPoly, partialP_homogMomPoly_succ, homogMomPoly_apply]
  have hexpand (I : Fin N) :
      (∑ a : Fin k₁ → Fin N, monomialP k₁ a z * spatialPartial I (C₁ a) z.1) *
          (((m₂ + 1 : ℕ) : ℝ) *
            ∑ b' : Fin m₂ → Fin N,
              (∏ r : Fin m₂, z.2 (b' r)) * contractComomentFirst C₂ I b' z.1) =
        ∑ p : (Fin k₁ → Fin N) × (Fin m₂ → Fin N),
          (monomialP k₁ p.1 z * monomialP m₂ p.2 z) *
            (((m₂ + 1 : ℕ) : ℝ) *
              (spatialPartial I (C₁ p.1) z.1 * C₂ (Fin.cons I p.2) z.1)) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    simp only [monomialP_apply, contractComomentFirst_apply]
    ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  let eCast : (Fin (k₁ + (m₂ + 1) - 1) → Fin N) ≃ (Fin (k₁ + m₂) → Fin N) :=
    Equiv.arrowCongr (Fin.castOrderIso hlen.symm).toEquiv (Equiv.refl (Fin N))
  rw [← Equiv.sum_comp (eCast.trans (splitMultiIdxEquiv N k₁ m₂))]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hleft : ((eCast.trans (splitMultiIdxEquiv N k₁ m₂)) idx).1 =
      splitIdxLeft (idx ∘ Fin.cast hlen) := rfl
  have hright : ((eCast.trans (splitMultiIdxEquiv N k₁ m₂)) idx).2 =
      splitIdxRight (idx ∘ Fin.cast hlen) := rfl
  have hmon : monomialP k₁ (splitIdxLeft (idx ∘ Fin.cast hlen)) z *
      monomialP m₂ (splitIdxRight (idx ∘ Fin.cast hlen)) z =
      monomialP (k₁ + (m₂ + 1) - 1) idx z := by
    simp only [monomialP_apply, splitIdxLeft_apply, splitIdxRight_apply]
    rw [← Fin.prod_univ_add (fun u ↦ z.2 ((idx ∘ Fin.cast hlen) u))]
    exact Equiv.prod_comp (Fin.castOrderIso hlen).toEquiv (fun u ↦ z.2 (idx u))
  rw [hleft, hright, hmon]
  congr 2
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  congr 1
  exact (apply_snocCastIdx_eq_cons hk₂ C₂ _ I z.1).symm

/-- Exact Poisson bracket of two homogeneous momentum polynomials ($k_1, k_2 \ge 1$):
$\{I(C_1), I(C_2)\} = I(\mathrm{schoutenPairComoment}\;C_1\;C_2)$. -/
theorem homogMomPoly_bracket {N k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (C₁ : SmoothComoment N k₁) (C₂ : SmoothComoment N k₂) :
    ⁅homogMomPoly C₁, homogMomPoly C₂⁆ =
      homogMomPoly (schoutenPairComoment hk₁ hk₂ C₁ C₂) := by
  ext z
  rw [PhaseSpaceFunc.lie_apply, canonicalPoissonBracket_apply, pairing_eq_sum, pairing_eq_sum,
    homogMomPoly_apply_monomialP]
  simp only [schoutenPairComoment_apply]
  rw [sum_monomialP_symmetrizeTensorField, sum_partialQ_mul_partialP_homog hk₂ C₁ C₂ z,
    sum_partialQ_mul_partialP_homog hk₁ C₂ C₁ z]
  let eIso : Fin (k₂ + k₁ - 1) ≃ Fin (k₁ + k₂ - 1) :=
    (Fin.castOrderIso (by omega : k₂ + k₁ - 1 = k₁ + k₂ - 1)).toEquiv
  let eComm : (Fin (k₁ + k₂ - 1) → Fin N) ≃ (Fin (k₂ + k₁ - 1) → Fin N) :=
    Equiv.arrowCongr eIso.symm (Equiv.refl (Fin N))
  rw [← Equiv.sum_comp eComm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hm : monomialP (k₂ + k₁ - 1) (eComm idx) z = monomialP (k₁ + k₂ - 1) idx z := by
    simp only [monomialP_apply]
    exact Equiv.prod_comp eIso (fun u ↦ z.2 (idx u))
  have hc : (eComm idx) ∘ Fin.cast (by omega : k₂ + (k₁ - 1) = k₂ + k₁ - 1) =
      idx ∘ Fin.cast (by omega : k₂ + (k₁ - 1) = k₁ + k₂ - 1) := by
    funext i; rfl
  rw [hm, hc, rawSchoutenPairField_apply]
  ring

/-- Truncated homogeneous monomial bracket Eq. `\eqref{monomial_bracket}`: projecting the Poisson
bracket of two homogeneous momentum polynomials of degrees $k_1, k_2 \ge 1$ modulo $p^{m_0+1}$
yields $0$ if $k_1 + k_2 - 1 > m_0$ and `homogMomPoly (schoutenPairComoment ...)` otherwise. -/
theorem homogMomPoly_truncated_bracket {N k₁ k₂ : ℕ} (m₀ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (C₁ : SmoothComoment N k₁) (C₂ : SmoothComoment N k₂) :
    let s₁ : isostaticPhaseSubalgebra N := ⟨homogMomPoly C₁, homogMomPoly_zero_p_of_pos hk₁ C₁⟩
    let s₂ : isostaticPhaseSubalgebra N := ⟨homogMomPoly C₂, homogMomPoly_zero_p_of_pos hk₂ C₂⟩
    (momPolyEmbedIsostatic m₀ (momTaylorExtract m₀ ⁅s₁, s₂⁆) : PhaseSpaceFunc N) =
      if k₁ + k₂ - 1 ≤ m₀ then homogMomPoly (schoutenPairComoment hk₁ hk₂ C₁ C₂) else 0 := by
  intro s₁ s₂
  have hlie : (⁅s₁, s₂⁆ : isostaticPhaseSubalgebra N).1 =
      homogMomPoly (schoutenPairComoment hk₁ hk₂ C₁ C₂) :=
    homogMomPoly_bracket hk₁ hk₂ C₁ C₂
  have hpi : momTaylorExtract m₀ ⁅s₁, s₂⁆ =
      SmoothComomentVec.single 1 m₀ (k₁ + k₂ - 1) (schoutenPairComoment hk₁ hk₂ C₁ C₂) := by
    ext d idx q
    have hd := congrFun (congrFun
      (congrArg SmoothComoment.val
        (momTaylorComoment_homogMomPoly (d := d.1) (schoutenPairComoment hk₁ hk₂ C₁ C₂))) idx) q
    rw [momTaylorExtract_apply, hlie]
    rw [momTaylorComoment_apply] at hd
    rw [hd]
    simp [SmoothComomentVec.single_apply]
  rw [hpi]
  ext z
  rw [coe_momPolyEmbedIsostatic, momPolyEmbed_apply]
  by_cases hle : k₁ + k₂ - 1 ≤ m₀
  · simp only [hle, ↓reduceIte]
    let d₀ : Finset.Icc 1 m₀ := ⟨k₁ + k₂ - 1, Finset.mem_Icc.mpr ⟨by omega, hle⟩⟩
    rw [Finset.sum_eq_single d₀]
    · simp [d₀, homogMomPoly_apply]
    · intro d _ hd
      have hne : k₁ + k₂ - 1 ≠ d.1 := fun hv ↦ hd (Subtype.ext hv.symm)
      rw [SmoothComomentVec.single_apply_ne d hne]
      simp
    · intro hd₀; exact False.elim (hd₀ (Finset.mem_univ d₀))
  · simp only [hle, ↓reduceIte, PhaseSpaceFunc.zero_apply]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    have hdle := (Finset.mem_Icc.mp d.2).2
    have hne : k₁ + k₂ - 1 ≠ d.1 := by omega
    rw [SmoothComomentVec.single_apply_ne d hne]
    simp

/-- The truncated fluid comoment Lie bracket $[\bm{C}_1, \bm{C}_2]_{m_0} \in \mathcal{C}_1^{m_0}$
defined directly by Eq. `\eqref{s_bracket}`: its degree-$k$ entry sums the symmetrized Schouten
concomitant over all pairs $(k_1, k_2)$ with $1 \le k_1, k_2 \le m_0$ and $k_1 + k_2 - 1 = k$. -/
noncomputable def comomentBracket {N : ℕ} (m₀ : ℕ)
    (C₁ C₂ : SmoothComomentVec N 1 m₀) : SmoothComomentVec N 1 m₀ where
  component k :=
    ∑ k₁ : Finset.Icc 1 m₀, ∑ k₂ : Finset.Icc 1 m₀,
      if h : k₁.1 + k₂.1 - 1 = k.1 then
        (schoutenPairComoment (Finset.mem_Icc.mp k₁.2).1 (Finset.mem_Icc.mp k₂.2).1
          (C₁ k₁) (C₂ k₂)).castDeg h
      else 0

noncomputable instance {N m₀ : ℕ} :
    Bracket (SmoothComomentVec N 1 m₀) (SmoothComomentVec N 1 m₀) := ⟨comomentBracket m₀⟩

@[simp]
theorem comomentBracket_def {N m₀ : ℕ} (C₁ C₂ : SmoothComomentVec N 1 m₀) :
    ⁅C₁, C₂⁆ = comomentBracket m₀ C₁ C₂ := by rfl

theorem comomentBracket_apply {N m₀ : ℕ} (C₁ C₂ : SmoothComomentVec N 1 m₀)
    (k : Finset.Icc 1 m₀) :
    (comomentBracket m₀ C₁ C₂) k =
      ∑ k₁ : Finset.Icc 1 m₀, ∑ k₂ : Finset.Icc 1 m₀,
        if h : k₁.1 + k₂.1 - 1 = k.1 then
          (schoutenPairComoment (Finset.mem_Icc.mp k₁.2).1 (Finset.mem_Icc.mp k₂.2).1
            (C₁ k₁) (C₂ k₂)).castDeg h
        else 0 := by rfl

private theorem momTaylorExtract_lie_momPolyEmbed {N : ℕ} (m₀ : ℕ)
    (C₁ C₂ : SmoothComomentVec N 1 m₀) :
    momTaylorExtract m₀ ⁅momPolyEmbedIsostatic m₀ C₁, momPolyEmbedIsostatic m₀ C₂⁆ =
      comomentBracket m₀ C₁ C₂ := by
  have hexp (C : SmoothComomentVec N 1 m₀) :
      momPolyEmbedIsostatic m₀ C =
        ∑ k : Finset.Icc 1 m₀,
          (⟨homogMomPoly (C k),
            homogMomPoly_zero_p_of_pos (Finset.mem_Icc.mp k.2).1 (C k)⟩ :
              isostaticPhaseSubalgebra N) := by
    apply Subtype.ext; ext z
    rw [coe_momPolyEmbedIsostatic, momPolyEmbed_eq_sum, phaseSpaceFunc_sum_apply]
    have hcoe : ∀ (s : Finset (Finset.Icc 1 m₀)),
        ((∑ k ∈ s,
          (⟨homogMomPoly (C k),
            homogMomPoly_zero_p_of_pos (Finset.mem_Icc.mp k.2).1 (C k)⟩ :
              isostaticPhaseSubalgebra N) : isostaticPhaseSubalgebra N) :
            PhaseSpaceFunc N) z =
          ∑ k ∈ s, homogMomPoly (C k) z := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hadd (x y : isostaticPhaseSubalgebra N) :
            ((x + y : isostaticPhaseSubalgebra N) : PhaseSpaceFunc N) = x.1 + y.1 := rfl
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, PhaseSpaceFunc.add_apply, ih]
    exact (hcoe Finset.univ).symm
  rw [hexp C₁, hexp C₂]
  simp only [lie_sum, sum_lie, map_sum]
  ext d idx q
  simp only [SmoothComomentVec.sum_apply, SmoothComoment.sum_apply, comomentBracket_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [momTaylorExtract_apply]
  let s₁ : isostaticPhaseSubalgebra N :=
    ⟨homogMomPoly (C₁ k₁), homogMomPoly_zero_p_of_pos (Finset.mem_Icc.mp k₁.2).1 (C₁ k₁)⟩
  let s₂ : isostaticPhaseSubalgebra N :=
    ⟨homogMomPoly (C₂ k₂), homogMomPoly_zero_p_of_pos (Finset.mem_Icc.mp k₂.2).1 (C₂ k₂)⟩
  have hlie : (⁅s₁, s₂⁆ : isostaticPhaseSubalgebra N).1 =
      homogMomPoly (schoutenPairComoment (Finset.mem_Icc.mp k₁.2).1
        (Finset.mem_Icc.mp k₂.2).1 (C₁ k₁) (C₂ k₂)) :=
    homogMomPoly_bracket (Finset.mem_Icc.mp k₁.2).1 (Finset.mem_Icc.mp k₂.2).1 (C₁ k₁) (C₂ k₂)
  change (d.1.factorial : ℝ)⁻¹ * momIteratedPartial d.1 (⁅s₁, s₂⁆.1) idx (q, 0) = _
  rw [hlie]
  have hd := congrFun (congrFun
    (congrArg SmoothComoment.val
      (momTaylorComoment_homogMomPoly (d := d.1)
        (schoutenPairComoment (Finset.mem_Icc.mp k₁.2).1
          (Finset.mem_Icc.mp k₂.2).1 (C₁ k₁) (C₂ k₂)))) idx) q
  rwa [momTaylorComoment_apply] at hd

/-- Intertwining identity $\Pi_{m_0}(\{s_1, s_2\}) = [\Pi_{m_0}(s_1), \Pi_{m_0}(s_2)]_{m_0}$
for all $s_1, s_2 \in C_{\mathfrak{s}}(P)$. -/
theorem momTaylorExtract_lie_eq_comomentBracket {N : ℕ} (m₀ : ℕ)
    (s₁ s₂ : isostaticPhaseSubalgebra N) :
    momTaylorExtract m₀ ⁅s₁, s₂⁆ =
      comomentBracket m₀ (momTaylorExtract m₀ s₁) (momTaylorExtract m₀ s₂) := by
  let p₁ := momPolyEmbedIsostatic m₀ (momTaylorExtract m₀ s₁)
  let p₂ := momPolyEmbedIsostatic m₀ (momTaylorExtract m₀ s₂)
  let r₁ := s₁ - p₁
  let r₂ := s₂ - p₂
  have hr₁ : r₁ ∈ vanishingOrderIdeal N m₀ := sub_momPolyEmbed_momTaylorExtract_mem_ideal m₀ s₁
  have hr₂ : r₂ ∈ vanishingOrderIdeal N m₀ := sub_momPolyEmbed_momTaylorExtract_mem_ideal m₀ s₂
  have hdiff : ⁅s₁, s₂⁆ - ⁅p₁, p₂⁆ ∈ vanishingOrderIdeal N m₀ := by
    have hcalc : ⁅p₁ + r₁, p₂ + r₂⁆ - ⁅p₁, p₂⁆ = ⁅p₁, r₂⁆ - ⁅p₂, r₁⁆ + ⁅r₁, r₂⁆ := by
      simp only [add_lie, lie_add]; rw [← lie_skew r₁ p₂]; abel
    rw [(add_sub_cancel p₁ s₁).symm, (add_sub_cancel p₂ s₂).symm, hcalc]
    exact add_mem (sub_mem ((vanishingOrderIdeal N m₀).lie_mem hr₂)
      ((vanishingOrderIdeal N m₀).lie_mem hr₁)) ((vanishingOrderIdeal N m₀).lie_mem hr₂)
  have hker : momTaylorExtract m₀ (⁅s₁, s₂⁆ - ⁅p₁, p₂⁆) = 0 := by
    rw [← LinearMap.mem_ker, ker_momTaylorExtract]; exact hdiff
  rw [sub_eq_zero.mp ((map_sub (momTaylorExtract m₀) _ _).symm.trans hker)]
  exact momTaylorExtract_lie_momPolyEmbed m₀ (momTaylorExtract m₀ s₁) (momTaylorExtract m₀ s₂)

private theorem momTaylorExtract_lie_embed_eq {N : ℕ} (m₀ : ℕ)
    (A B : SmoothComomentVec N 1 m₀) :
    momTaylorExtract m₀ ⁅momPolyEmbedIsostatic m₀ A, momPolyEmbedIsostatic m₀ B⁆ = ⁅A, B⁆ := by
  rw [momTaylorExtract_lie_eq_comomentBracket, momTaylorExtract_momPolyEmbed,
    momTaylorExtract_momPolyEmbed, comomentBracket_def]

/-- **Theorem 2 (`\label{moment_LA_thm}`)**: The space $\mathcal{C}_1^{m_0}$ of smooth fluid
comoment vectors equipped with the bracket Eq. `\eqref{s_bracket}` is a `LieRing`. -/
noncomputable instance {N m₀ : ℕ} : LieRing (SmoothComomentVec N 1 m₀) where
  add_lie C₁ C₂ C₃ := by
    rw [← momTaylorExtract_lie_embed_eq m₀ (C₁ + C₂) C₃, map_add, add_lie, map_add,
      momTaylorExtract_lie_embed_eq, momTaylorExtract_lie_embed_eq]
  lie_add C₁ C₂ C₃ := by
    rw [← momTaylorExtract_lie_embed_eq m₀ C₁ (C₂ + C₃), map_add, lie_add, map_add,
      momTaylorExtract_lie_embed_eq, momTaylorExtract_lie_embed_eq]
  lie_self C := by
    rw [← momTaylorExtract_lie_embed_eq m₀ C C, lie_self, map_zero]
  leibniz_lie C₁ C₂ C₃ := by
    let I := momPolyEmbedIsostatic (N := N) m₀
    have hL : ⁅C₁, ⁅C₂, C₃⁆⁆ = momTaylorExtract m₀ ⁅I C₁, ⁅I C₂, I C₃⁆⁆ := by
      rw [momTaylorExtract_lie_eq_comomentBracket, momTaylorExtract_momPolyEmbed,
        momTaylorExtract_lie_embed_eq, ← comomentBracket_def]
    have hR1 : momTaylorExtract m₀ ⁅⁅I C₁, I C₂⁆, I C₃⁆ = ⁅⁅C₁, C₂⁆, C₃⁆ := by
      rw [momTaylorExtract_lie_eq_comomentBracket, momTaylorExtract_momPolyEmbed,
        momTaylorExtract_lie_embed_eq, ← comomentBracket_def]
    have hR2 : momTaylorExtract m₀ ⁅I C₂, ⁅I C₁, I C₃⁆⁆ = ⁅C₂, ⁅C₁, C₃⁆⁆ := by
      rw [momTaylorExtract_lie_eq_comomentBracket, momTaylorExtract_momPolyEmbed,
        momTaylorExtract_lie_embed_eq, ← comomentBracket_def]
    rw [hL, leibniz_lie, map_add, hR1, hR2]

/-- **Theorem 2 (`\label{moment_LA_thm}`)**: $\mathcal{C}_1^{m_0}$ is a `LieAlgebra ℝ` under the
truncated Schouten comoment bracket Eq. `\eqref{s_bracket}`. -/
noncomputable instance {N m₀ : ℕ} : LieAlgebra ℝ (SmoothComomentVec N 1 m₀) where
  lie_smul c C₁ C₂ := by
    rw [← momTaylorExtract_lie_embed_eq m₀ C₁ (c • C₂), map_smul, lie_smul, map_smul,
      momTaylorExtract_lie_embed_eq]

/-- Explicit cyclic Jacobi identity for `comomentBracket` (Theorem 2). -/
theorem theorem2_comoment_jacobi {N m₀ : ℕ} (C₁ C₂ C₃ : SmoothComomentVec N 1 m₀) :
    comomentBracket m₀ C₁ (comomentBracket m₀ C₂ C₃) +
      comomentBracket m₀ C₂ (comomentBracket m₀ C₃ C₁) +
      comomentBracket m₀ C₃ (comomentBracket m₀ C₁ C₂) = 0 :=
  lie_jacobi C₁ C₂ C₃

/-- Weighted momentum Taylor coefficient extraction $\Pi_{m_0} : C_{\mathfrak{s}}(P)
\toₗ⁅\mathbb{R}⁆ \mathcal{C}_1^{m_0}$ bundled as a Lie algebra homomorphism (Section 5,
lines 491–493). -/
noncomputable def momTaylorExtractLieHom {N : ℕ} (m₀ : ℕ) :
    isostaticPhaseSubalgebra N →ₗ⁅ℝ⁆ SmoothComomentVec N 1 m₀ :=
  { momTaylorExtract m₀ with
    map_lie' := fun {s₁ s₂} ↦ momTaylorExtract_lie_eq_comomentBracket m₀ s₁ s₂ }

@[simp]
theorem momTaylorExtractLieHom_apply {N : ℕ} (m₀ : ℕ) (s : isostaticPhaseSubalgebra N) :
    momTaylorExtractLieHom m₀ s = momTaylorExtract m₀ s := by rfl

theorem ker_momTaylorExtractLieHom (N m₀ : ℕ) :
    (momTaylorExtractLieHom (N := N) m₀).ker = vanishingOrderIdeal N m₀ := by
  ext s
  change s ∈ LinearMap.ker (momTaylorExtract m₀) ↔ s ∈ vanishingOrderIdeal N m₀
  rw [ker_momTaylorExtract, LieSubmodule.mem_toSubmodule]

/-- Canonical Lie algebra isomorphism
$C_{\mathfrak{s}}(P) / \mathcal{I}_{m_0} \simeqₗ⁅\mathbb{R}⁆ \mathcal{C}_1^{m_0}$ from the proof
of Theorem 2. -/
noncomputable def quotientIsostaticLieEquiv {N : ℕ} (m₀ : ℕ) :
    (isostaticPhaseSubalgebra N ⧸ vanishingOrderIdeal N m₀) ≃ₗ⁅ℝ⁆
      SmoothComomentVec N 1 m₀ :=
  { quotientIsostaticLinearEquiv m₀ with
    map_lie' := fun {x y} ↦ by
      induction x using Submodule.Quotient.induction_on with | H s₁ =>
      induction y using Submodule.Quotient.induction_on with | H s₂ =>
      dsimp [quotientIsostaticLinearEquiv, LinearEquiv.ofLinearMap]
      rw [← LieSubmodule.Quotient.mk_bracket (I := vanishingOrderIdeal N m₀) s₁ s₂,
        Submodule.liftQ_apply, Submodule.liftQ_apply, Submodule.liftQ_apply]
      exact momTaylorExtract_lie_eq_comomentBracket m₀ s₁ s₂ }

@[simp]
theorem quotientIsostaticLieEquiv_mk {N : ℕ} (m₀ : ℕ) (s : isostaticPhaseSubalgebra N) :
    quotientIsostaticLieEquiv m₀ (LieSubmodule.Quotient.mk s) = momTaylorExtract m₀ s := by
  dsimp [quotientIsostaticLieEquiv, quotientIsostaticLinearEquiv, LinearEquiv.ofLinearMap]
  exact Submodule.liftQ_apply _ _ _

@[simp]
theorem quotientIsostaticLieEquiv_symm_apply {N : ℕ} (m₀ : ℕ)
    (C : SmoothComomentVec N 1 m₀) :
    (quotientIsostaticLieEquiv m₀).symm C =
      LieSubmodule.Quotient.mk (momPolyEmbedIsostatic m₀ C) := by
  dsimp [quotientIsostaticLieEquiv, quotientIsostaticLinearEquiv, LinearEquiv.ofLinearMap]
  rfl

/-! ### Remark 1 and Degree-0 Non-Closure -/

/-- **Remark 1 (`untruncatedSchouten_not_closed`)**: For $m_0 \ge 2$ and $N \ge 1$, the space
$C_1^{m_0}(P) = \mathrm{range}(I_1^{m_0})$ of momentum polynomials of degree between $1$ and $m_0$
is NOT closed under the untruncated Poisson bracket (equivalently, $\mathcal{C}_1^{m_0}$ is not
closed under the untruncated Schouten concomitant, because two degree-$m_0$ comoments produce a
nonzero degree-$(2 m_0 - 1)$ component with $2 m_0 - 1 > m_0$). -/
theorem untruncatedSchouten_not_closed {N m₀ : ℕ} (hN : 1 ≤ N) (hm₀ : 2 ≤ m₀) :
    ∃ C₁ C₂ : SmoothComomentVec N 1 m₀,
      ⁅momPolyEmbed 1 m₀ C₁, momPolyEmbed 1 m₀ C₂⁆ ∉ LinearMap.range (momPolyEmbed 1 m₀) := by
  let i₀ : Fin N := ⟨0, hN⟩
  let A₁ : SmoothComoment N m₀ :=
    ⟨fun _ q ↦ q i₀, fun _ _ ↦ rfl,
      fun _ ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i₀).contDiff⟩
  let A₂ : SmoothComoment N m₀ := ⟨fun _ _ ↦ 1, fun _ _ ↦ rfl, fun _ ↦ contDiff_const⟩
  let km : Finset.Icc 1 m₀ := ⟨m₀, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  refine ⟨SmoothComomentVec.single 1 m₀ m₀ A₁, SmoothComomentVec.single 1 m₀ m₀ A₂, ?_⟩
  have hemb (A : SmoothComoment N m₀) :
      momPolyEmbed 1 m₀ (SmoothComomentVec.single 1 m₀ m₀ A) = homogMomPoly A := by
    ext z; rw [momPolyEmbed_apply, Finset.sum_eq_single km]
    · simp [km, homogMomPoly_apply]
    · intro k _ hk
      have hne : m₀ ≠ k.1 := fun hv ↦ hk (Subtype.ext hv.symm)
      rw [SmoothComomentVec.single_apply_ne k hne]
      simp
    · intro hkm; exact False.elim (hkm (Finset.mem_univ km))
  rw [hemb A₁, hemb A₂, homogMomPoly_bracket (by omega) (by omega)]
  rintro ⟨C, hC⟩
  let d : ℕ := m₀ + m₀ - 1
  let idx₀ : Fin d → Fin N := fun _ ↦ i₀
  have hlhs : momTaylorComoment d (momPolyEmbed 1 m₀ C) idx₀ 0 = 0 := by
    rw [momTaylorComoment_apply]
    have hcoe : (momPolyEmbed 1 m₀ C : PhaseSpace N → ℝ) =
        fun w ↦ ∑ k : Finset.Icc 1 m₀, homogMomPoly (C k) w :=
      funext fun w ↦ by rw [momPolyEmbed_eq_sum, phaseSpaceFunc_sum_apply]
    rw [hcoe, momIteratedPartial_finset_sum Finset.univ d
      (fun k _ ↦ (homogMomPoly (C k)).smooth) idx₀ (0, 0), Finset.mul_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hkne : k.1 ≠ d := by have := (Finset.mem_Icc.mp k.2).2; omega
    rw [momIteratedPartial_homogMomPoly_zero_p]; simp [hkne]
  have hrhs : momTaylorComoment d
      (homogMomPoly (schoutenPairComoment (by omega) (by omega) A₁ A₂)) idx₀ 0 = (m₀ : ℝ) := by
    have hd := congrArg (fun X : SmoothComoment N d ↦ X idx₀ 0)
      (momTaylorComoment_homogMomPoly (d := d)
        (schoutenPairComoment (by omega) (by omega) A₁ A₂))
    have hd' : (momTaylorComoment d
        (homogMomPoly (schoutenPairComoment (by omega) (by omega) A₁ A₂))) idx₀ 0 =
        symmetrizeTensorField (rawSchoutenPairField (by omega) (by omega) A₁ A₂) idx₀ 0 := by
      rw [hd]
      split_ifs with h
      · rw [SmoothComoment.castDeg_apply, schoutenPairComoment_apply]
        rfl
      · exact False.elim (h rfl)
    rw [hd', symmetrizeTensorField_apply]
    have hraw (σ : Equiv.Perm (Fin d)) :
        rawSchoutenPairField (by omega) (by omega) A₁ A₂ (idx₀ ∘ σ) 0 = (m₀ : ℝ) := by
      rw [rawSchoutenPairField_apply]
      have hs1 (I : Fin N) :
          spatialPartial I
            (A₁ (splitIdxLeft ((idx₀ ∘ σ) ∘ Fin.cast (by omega : m₀ + (m₀ - 1) = m₀ + m₀ - 1))))
            0 = if i₀ = I then 1 else 0 := by
        rw [spatialPartial_eq]
        change fderiv ℝ
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i₀) 0 (Pi.single I 1) = _
        rw [(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i₀).fderiv]
        change (Pi.single I (1 : ℝ) : ConfigSpace N) i₀ = _; rw [Pi.single_apply]
      have hs2 (I : Fin N) :
          spatialPartial I
            (A₂ (splitIdxLeft ((idx₀ ∘ σ) ∘ Fin.cast (by omega : m₀ + (m₀ - 1) = m₀ + m₀ - 1))))
            0 = 0 := by
        have h1 :
            A₂ (splitIdxLeft ((idx₀ ∘ σ) ∘ Fin.cast (by omega : m₀ + (m₀ - 1) = m₀ + m₀ - 1))) =
              fun _ ↦ 1 := rfl
        rw [h1, spatialPartial_const]
      have hA2 (idx' : Fin m₀ → Fin N) : A₂ idx' 0 = 1 := rfl
      simp_rw [hs1, hs2, hA2, mul_one, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro I _ hI; simp [hI.symm]
      · intro hi0; exact False.elim (hi0 (Finset.mem_univ i₀))
    simp_rw [hraw, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    have hfac : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  have heq := congrArg (fun s ↦ momTaylorComoment d s idx₀ 0) hC
  rw [hlhs, hrhs] at heq
  exact Nat.cast_ne_zero.mpr (by omega) heq.symm

/-- Subspace of all smooth phase-space functions $r \in C(P)$ vanishing to momentum order $\ell$
at $p = 0$ (whose quotient $C(P) / \tilde{\mathcal{I}}_{m_0}$ is linearly isomorphic to
$\mathcal{C}_0^{m_0}$). -/
noncomputable def vanishingOrderSubspaceFull (N ℓ : ℕ) : Submodule ℝ (PhaseSpaceFunc N) where
  carrier := {r | ∀ k ≤ ℓ, ∀ (idx : Fin k → Fin N) (q : ConfigSpace N),
    momIteratedPartial k r idx (q, 0) = 0}
  zero_mem' k _ idx q := momIteratedPartial_zero_fn k idx (q, 0)
  add_mem' {r₁ r₂} h₁ h₂ k hk idx q := by
    change momIteratedPartial k (fun w ↦ r₁ w + r₂ w) idx (q, 0) = 0
    rw [momIteratedPartial_add k r₁.smooth r₂.smooth, h₁ k hk idx q, h₂ k hk idx q, add_zero]
  smul_mem' c {r} hr k hk idx q := by
    change momIteratedPartial k (fun w ↦ c * r w) idx (q, 0) = 0
    rw [momIteratedPartial_smul k c r.smooth, hr k hk idx q, mul_zero]

@[simp]
theorem mem_vanishingOrderSubspaceFull_iff {N ℓ : ℕ} (r : PhaseSpaceFunc N) :
    r ∈ vanishingOrderSubspaceFull N ℓ ↔
      ∀ k ≤ ℓ, ∀ (idx : Fin k → Fin N) (q : ConfigSpace N),
        momIteratedPartial k r idx (q, 0) = 0 := by rfl

/-- Degree-0 non-closure (line 372): Unlike $C_{\mathfrak{s}}(P)$, the full space $C(P)$ (and
even degree-$0$ momentum polynomials $C_0^{m_0}(P)$) does NOT normalize
`vanishingOrderSubspaceFull N m₀` under the Poisson bracket for $N \ge 1$, so $\mathcal{C}_0^{m_0}$
does not inherit a quotient Lie algebra structure from $C(P)$. -/
theorem momPolyFromZero_not_quotient_by_vanishing {N : ℕ} (hN : 1 ≤ N) (m₀ : ℕ) :
    ∃ (r : PhaseSpaceFunc N) (C₀ : SmoothComomentVec N 0 m₀),
      r ∈ vanishingOrderSubspaceFull N m₀ ∧
        ⁅r, momPolyEmbed 0 m₀ C₀⁆ ∉ vanishingOrderSubspaceFull N m₀ := by
  let i₀ : Fin N := ⟨0, hN⟩
  let A_top : SmoothComoment N (m₀ + 1) :=
    ⟨fun idx _ ↦ if idx = (fun _ ↦ i₀) then 1 else 0,
      fun σ idx ↦ by
        funext _
        have hiff : idx ∘ σ = (fun _ ↦ i₀) ↔ idx = (fun _ ↦ i₀) :=
          ⟨fun h ↦ funext fun a ↦ by simpa using congrFun h (σ.symm a), fun h ↦ by rw [h]; rfl⟩
        simp [hiff],
      fun _ ↦ contDiff_const⟩
  let σ₀ : SmoothComoment N 0 :=
    ⟨fun _ q ↦ q i₀, fun _ _ ↦ rfl,
      fun _ ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i₀).contDiff⟩
  let C₀ : SmoothComomentVec N 0 m₀ := SmoothComomentVec.single 0 m₀ 0 σ₀
  refine ⟨homogMomPoly A_top, C₀, ?_, ?_⟩
  · rw [mem_vanishingOrderSubspaceFull_iff]
    intro k hk idx q
    rw [momIteratedPartial_homogMomPoly_zero_p]
    have hne : m₀ + 1 ≠ k := by omega
    simp [hne]
  · intro hmem
    rw [mem_vanishingOrderSubspaceFull_iff] at hmem
    have hemb0 : momPolyEmbed 0 m₀ C₀ = homogMomPoly σ₀ := by
      ext z
      let k0 : Finset.Icc 0 m₀ := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
      rw [momPolyEmbed_apply, Finset.sum_eq_single k0]
      · simp [C₀, k0, homogMomPoly_apply]
      · intro k _ hk
        have hne : 0 ≠ k.1 := fun hv ↦ hk (Subtype.ext hv.symm)
        rw [SmoothComomentVec.single_apply_ne k hne]
        simp
      · intro hk0; exact False.elim (hk0 (Finset.mem_univ k0))
    rw [hemb0] at hmem
    have hbr : ((⁅homogMomPoly A_top, homogMomPoly σ₀⁆ : PhaseSpaceFunc N) : PhaseSpace N → ℝ) =
        fun w ↦ (-((m₀ + 1 : ℕ) : ℝ)) * homogMomPoly (contractComomentFirst A_top i₀) w := by
      funext z
      rw [PhaseSpaceFunc.lie_apply, canonicalPoissonBracket_apply, pairing_eq_sum, pairing_eq_sum]
      have hp0 (I : Fin N) : partialP (homogMomPoly σ₀) z I = 0 :=
        partialP_homogMomPoly_zero σ₀ z I
      have hq_top (I : Fin N) : partialQ (homogMomPoly A_top) z I = 0 := by
        rw [partialQ_homogMomPoly]; refine Finset.sum_eq_zero fun idx _ ↦ ?_
        have hconst : A_top idx = fun _ ↦ if idx = (fun _ ↦ i₀) then 1 else 0 := rfl
        have hc : spatialPartial I (A_top idx) z.1 = 0 := by rw [hconst, spatialPartial_const]
        rw [hc, mul_zero]
      have hq0 (I : Fin N) : partialQ (homogMomPoly σ₀) z I = if i₀ = I then 1 else 0 := by
        rw [partialQ_homogMomPoly, Fintype.sum_unique]
        have hm1 : monomialP 0 default z = 1 := monomialP_zero default z
        have hs : spatialPartial I (σ₀ default) z.1 = if i₀ = I then 1 else 0 := by
          rw [spatialPartial_eq]
          change fderiv ℝ
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i₀) z.1
            (Pi.single I 1) = _
          rw [(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i₀).fderiv]
          change (Pi.single I (1 : ℝ) : ConfigSpace N) i₀ = _; rw [Pi.single_apply]
        rw [hm1, hs, one_mul]
      simp_rw [hp0, hq_top, hq0, mul_zero, Finset.sum_const_zero, zero_sub,
        partialP_homogMomPoly_succ]
      rw [Finset.sum_eq_single i₀]
      · simp; ring
      · intro I _ hI; simp [hI.symm]
      · intro hi0; exact False.elim (hi0 (Finset.mem_univ i₀))
    have hval := hmem m₀ le_rfl (fun _ ↦ i₀) 0
    rw [hbr, momIteratedPartial_smul m₀ (-((m₀ + 1 : ℕ) : ℝ))
      (homogMomPoly (contractComomentFirst A_top i₀)).smooth,
      momIteratedPartial_homogMomPoly_zero_p] at hval
    simp only [↓reduceDIte, SmoothComoment.castDeg_rfl] at hval
    have hA : contractComomentFirst A_top i₀ (fun _ : Fin m₀ ↦ i₀) 0 = 1 := by
      rw [contractComomentFirst_apply]
      have hcons : Fin.cons i₀ (fun _ : Fin m₀ ↦ i₀) = (fun _ ↦ i₀) :=
        funext fun a ↦ Fin.cases rfl (fun _ ↦ rfl) a
      have hvalA : A_top (Fin.cons i₀ (fun _ : Fin m₀ ↦ i₀)) 0 =
          if Fin.cons i₀ (fun _ : Fin m₀ ↦ i₀) = (fun _ ↦ i₀) then (1 : ℝ) else 0 := rfl
      rw [hvalA, hcons]; simp
    rw [hA, mul_one] at hval
    exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m₀)) hval

end Papers.arxiv_2308_02733
end
