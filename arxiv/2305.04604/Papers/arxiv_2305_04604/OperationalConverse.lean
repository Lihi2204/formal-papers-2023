module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Computation of Rate-Distortion-Perception Function under f-Divergence Perception
   Constraints", arXiv:2305.04604 (v1), https://arxiv.org/abs/2305.04604. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04604.FDivergenceAndRDPF

/-!
# Operational RDPF Single-Letter Converse and Zero-Entropy Counterexample

Formalization of the single-letter converse and the zero-entropy boundary counterexample for
Section II (Theorem 1) of Giuseppe Serra, Photios A. Stavrou, and Marios Kountouris, *Computation
of Rate-Distortion-Perception Function under $f$-Divergence Perception Constraints*
(`arXiv:2305.04604v1`), proved entirely under standard Lean axioms:

1. **Single-letter converse** (`rdpf_le_operationalRDPF`): via `toReal_pi_apply`, the coordinate
   channels `coordChannel`, time-sharing average channel `avgChannel`, convexity of `mutualInfo`
   and `D_div p ·`, and the discrete Gibbs inequality `sum_mutualInfo_coordChannel_le_log_card`.
2. **Zero-rate equality** (`operationalRDPF_eq_rdpf_zero`): whenever a deterministic constant
   reconstruction is `(D, P)`-feasible, the operational and information-theoretic RDPFs vanish.
3. **Boundary counterexample for zero-entropy sources** (`thm1_counterexample_fRdpf_eq_zero`,
   `thm1_counterexample_no_achievable_rate`): on `Bool` with `p = PMF.pure false` and squared
   Hellinger $f$-divergence, `fRdpf = 0` while no finite rate is achievable by deterministic codes.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_04604

open Filter InformationTheory MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Section 1: Coordinate channels, time-sharing, and the single-letter converse -/

section SingleLetterConverse

/-- Real-valued probability mass of an i.i.d. product sequence under `PMF.pi`. -/
theorem toReal_pi_apply {X : Type*} {n : ℕ} (p : PMF X) (ω : Fin n → X) :
    ((PMF.pi fun _ : Fin n ↦ p) ω).toReal = ∏ i : Fin n, (p (ω i)).toReal := by
  rw [PMF.pi_apply, ENNReal.toReal_prod]

private lemma pi_update_sum_ennreal {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (p : PMF X)
    (i : Fin n) (x : X) (g : (Fin n → X) → ℝ≥0∞) :
    p x * ∑ ω : Fin n → X, (PMF.pi fun _ : Fin n ↦ p) ω * g (Function.update ω i x) =
      ∑ ω : Fin n → X, if ω i = x then (PMF.pi fun _ : Fin n ↦ p) ω * g ω else 0 := by
  let e : (Fin n → X) ≃ X × (∀ j : {j : Fin n // j ≠ i}, X) :=
    Equiv.piSplitAt i (fun _ : Fin n ↦ X)
  have hpi : ∀ ω : Fin n → X,
      (PMF.pi fun _ : Fin n ↦ p) ω =
        p (ω i) * ∏ j : {j : Fin n // j ≠ i}, p (ω j.1) := fun ω ↦ by
    rw [PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ (fun j ↦ p (ω j)) (Finset.mem_univ i)]
    congr 1
    refine Finset.prod_bij (fun (j : {j : Fin n // j ≠ i}) _ ↦ j.1)
      (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl) |>.symm
  have hupd : ∀ (u : X) (r : ∀ j : {j : Fin n // j ≠ i}, X),
      Function.update (e.symm (u, r)) i x = e.symm (x, r) := fun u r ↦ by
    apply e.injective
    simp only [Equiv.apply_symm_apply]
    ext
    · simp [e]
    · rename_i j
      simp [e, j.2]
  rw [← e.symm.sum_comp, ← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  conv_lhs =>
    rw [Finset.mul_sum]
    arg 2; ext u
    rw [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  have hrhs :
      ∑ u : X, ∑ r : ∀ j : {j : Fin n // j ≠ i}, X,
          (if (e.symm (u, r)) i = x then (PMF.pi fun _ : Fin n ↦ p) (e.symm (u, r)) *
              g (e.symm (u, r)) else 0) =
        ∑ r : ∀ j : {j : Fin n // j ≠ i}, X,
          (PMF.pi fun _ : Fin n ↦ p) (e.symm (x, r)) * g (e.symm (x, r)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have heval : ∀ u : X, (e.symm (u, r)) i = u := fun u ↦ by simp [e]
    simp_rw [heval]
    simp
  rw [hrhs]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hterm : ∀ u : X,
      p x * ((PMF.pi fun _ : Fin n ↦ p) (e.symm (u, r)) * g (Function.update (e.symm (u, r)) i x)) =
        p u * ((PMF.pi fun _ : Fin n ↦ p) (e.symm (x, r)) * g (e.symm (x, r))) := fun u ↦ by
    rw [hupd u r, hpi (e.symm (u, r)), hpi (e.symm (x, r))]
    have hu_i : (e.symm (u, r)) i = u := by simp [e]
    have hx_i : (e.symm (x, r)) i = x := by simp [e]
    have hrest : ∀ j : {j : Fin n // j ≠ i}, (e.symm (u, r)) j.1 = (e.symm (x, r)) j.1 := fun j ↦ by
      simp [e, j.2]
    rw [hu_i, hx_i]
    simp_rw [hrest]
    ring
  simp_rw [hterm, ← Finset.sum_mul]
  have hsum1 : ∑ u : X, p u = 1 := by simpa [tsum_fintype] using p.tsum_coe
  rw [hsum1, one_mul]

private lemma pi_update_sum {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (p : PMF X)
    (i : Fin n) (x : X) (g : (Fin n → X) → ℝ) :
    (p x).toReal * ∑ ω : Fin n → X, ((PMF.pi fun _ : Fin n ↦ p) ω).toReal *
        g (Function.update ω i x) =
      ∑ ω : Fin n → X, if ω i = x then ((PMF.pi fun _ : Fin n ↦ p) ω).toReal * g ω else 0 := by
  let e : (Fin n → X) ≃ X × (∀ j : {j : Fin n // j ≠ i}, X) :=
    Equiv.piSplitAt i (fun _ : Fin n ↦ X)
  have hpi : ∀ ω : Fin n → X,
      ((PMF.pi fun _ : Fin n ↦ p) ω).toReal =
        (p (ω i)).toReal * ∏ j : {j : Fin n // j ≠ i}, (p (ω j.1)).toReal := fun ω ↦ by
    rw [toReal_pi_apply,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ (p (ω j)).toReal) (Finset.mem_univ i)]
    congr 1
    refine (Finset.prod_bij (fun (j : {j : Fin n // j ≠ i}) _ ↦ j.1)
      (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  have hupd : ∀ (u : X) (r : ∀ j : {j : Fin n // j ≠ i}, X),
      Function.update (e.symm (u, r)) i x = e.symm (x, r) := fun u r ↦ by
    apply e.injective
    simp only [Equiv.apply_symm_apply]
    ext
    · simp [e]
    · rename_i j
      simp [e, j.2]
  rw [← e.symm.sum_comp, ← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  conv_lhs =>
    rw [Finset.mul_sum]
    arg 2; ext u
    rw [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  have hrhs :
      ∑ u : X, ∑ r : ∀ j : {j : Fin n // j ≠ i}, X,
          (if (e.symm (u, r)) i = x then ((PMF.pi fun _ : Fin n ↦ p) (e.symm (u, r))).toReal *
              g (e.symm (u, r)) else 0) =
        ∑ r : ∀ j : {j : Fin n // j ≠ i}, X,
          ((PMF.pi fun _ : Fin n ↦ p) (e.symm (x, r))).toReal * g (e.symm (x, r)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have heval : ∀ u : X, (e.symm (u, r)) i = u := fun u ↦ by simp [e]
    simp_rw [heval]; simp
  rw [hrhs]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hterm : ∀ u : X,
      (p x).toReal * (((PMF.pi fun _ : Fin n ↦ p) (e.symm (u, r))).toReal *
          g (Function.update (e.symm (u, r)) i x)) =
        (p u).toReal * (((PMF.pi fun _ : Fin n ↦ p) (e.symm (x, r))).toReal *
          g (e.symm (x, r))) := fun u ↦ by
    rw [hupd u r, hpi (e.symm (u, r)), hpi (e.symm (x, r))]
    have hu_i : (e.symm (u, r)) i = u := by simp [e]
    have hx_i : (e.symm (x, r)) i = x := by simp [e]
    have hrest : ∀ j : {j : Fin n // j ≠ i}, (e.symm (u, r)) j.1 = (e.symm (x, r)) j.1 := fun j ↦ by
      simp [e, j.2]
    rw [hu_i, hx_i]; simp_rw [hrest]; ring
  simp_rw [hterm, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- The $i$-th single-letter coordinate transition channel $Q_{\hat{x}_i \mid x_i}$ induced by a
deterministic block code under an i.i.d. source `p`. -/
def coordChannel {X : Type*} {n M : ℕ} (p : PMF X) (code : DeterministicCode X n M)
    (i : Fin n) : X → PMF X :=
  fun x ↦ (PMF.pi fun _ : Fin n ↦ p).map fun ω ↦ code.dec (code.enc (Function.update ω i x)) i

theorem coordChannel_def {X : Type*} {n M : ℕ} (p : PMF X) (code : DeterministicCode X n M)
    (i : Fin n) :
    coordChannel p code i =
      fun x ↦ (PMF.pi fun _ : Fin n ↦ p).map fun ω ↦
        code.dec (code.enc (Function.update ω i x)) i := by rfl

private lemma joint_coordChannel_toReal {X : Type*} [Fintype X] [DecidableEq X] {n M : ℕ}
    (p : PMF X) (code : DeterministicCode X n M) (i : Fin n) (x y : X) :
    (p x).toReal * (coordChannel p code i x y).toReal =
      ∑ ω : Fin n → X,
        if ω i = x ∧ code.dec (code.enc ω) i = y then
          ((PMF.pi fun _ : Fin n ↦ p) ω).toReal else 0 := by
  have hmap : (coordChannel p code i x y).toReal =
      ∑ ω : Fin n → X, ((PMF.pi fun _ : Fin n ↦ p) ω).toReal *
        (if code.dec (code.enc (Function.update ω i x)) i = y then (1 : ℝ) else 0) := by
    rw [coordChannel_def, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun ω _ ↦ by
        split_ifs
        · exact (PMF.pi fun _ : Fin n ↦ p).apply_ne_top ω
        · exact ENNReal.zero_ne_top]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : code.dec (code.enc (Function.update ω i x)) i = y
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hmap, pi_update_sum p i x (fun ω ↦ if code.dec (code.enc ω) i = y then (1 : ℝ) else 0)]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h1 : ω i = x <;> by_cases h2 : code.dec (code.enc ω) i = y <;> simp [h1, h2]

/-- The output marginal induced by `coordChannel p code i` equals `coordMarginal p code i`. -/
theorem inducedMarginal_coordChannel {X : Type*} [Finite X] {n M : ℕ} (p : PMF X)
    (code : DeterministicCode X n M) (i : Fin n) :
    inducedMarginal p (coordChannel p code i) = coordMarginal p code i := by
  classical
  have : Fintype X := Fintype.ofFinite X
  ext y
  rw [inducedMarginal_def, PMF.bind_apply, tsum_fintype, coordMarginal_def, PMF.map_apply,
    tsum_fintype]
  have hstep : ∀ x : X,
      p x * coordChannel p code i x y =
        ∑ ω : Fin n → X,
          if ω i = x then (PMF.pi fun _ : Fin n ↦ p) ω *
            (if y = code.dec (code.enc ω) i then 1 else 0) else 0 := fun x ↦ by
    rw [coordChannel_def, PMF.map_apply, tsum_fintype]
    have hrew : ∑ ω : Fin n → X,
          (if y = code.dec (code.enc (Function.update ω i x)) i then
            (PMF.pi fun _ : Fin n ↦ p) ω else 0) =
        ∑ ω : Fin n → X, (PMF.pi fun _ : Fin n ↦ p) ω *
          (if y = code.dec (code.enc (Function.update ω i x)) i then 1 else 0) :=
      Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> simp
    rw [hrew, pi_update_sum_ennreal p i x (fun ω ↦ if y = code.dec (code.enc ω) i then 1 else 0)]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  split_ifs <;> simp

/-- Uniform probability mass function on `Fin n` for `0 < n`. -/
def uniformFinPMF {n : ℕ} (hn : 0 < n) : PMF (Fin n) :=
  PMF.ofFintype (fun _ : Fin n ↦ ((n : ℝ≥0∞))⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n))

@[simp]
theorem uniformFinPMF_apply {n : ℕ} (hn : 0 < n) (i : Fin n) :
    uniformFinPMF hn i = ((n : ℝ≥0∞))⁻¹ :=
  PMF.ofFintype_apply _ _

/-- The time-sharing average channel $\bar{Q} = \frac{1}{n} \sum_{i=1}^n Q_{\hat{x}_i \mid x_i}$
associated with a deterministic block code of positive blocklength `n`. -/
def avgChannel {X : Type*} {n M : ℕ} (p : PMF X) (code : DeterministicCode X n M)
    (hn : 0 < n) : X → PMF X :=
  fun x ↦ (uniformFinPMF hn).bind fun i ↦ coordChannel p code i x

theorem avgChannel_def {X : Type*} {n M : ℕ} (p : PMF X) (code : DeterministicCode X n M)
    (hn : 0 < n) :
    avgChannel p code hn =
      fun x ↦ (uniformFinPMF hn).bind fun i ↦ coordChannel p code i x := by rfl

private lemma toReal_avgChannel_apply {X : Type*} {n M : ℕ} (p : PMF X)
    (code : DeterministicCode X n M) (hn : 0 < n) (x y : X) :
    (avgChannel p code hn x y).toReal =
      (1 / (n : ℝ)) * ∑ i : Fin n, (coordChannel p code i x y).toReal := by
  rw [avgChannel_def, PMF.bind_apply, tsum_fintype]
  have hne : ∀ i : Fin n, uniformFinPMF hn i * coordChannel p code i x y ≠ ⊤ := fun i ↦
    ENNReal.mul_ne_top ((uniformFinPMF hn).apply_ne_top i)
      ((coordChannel p code i x).apply_ne_top y)
  rw [ENNReal.toReal_sum fun i _ ↦ hne i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_mul, uniformFinPMF_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, one_div]

/-- The expected per-symbol distortion of a deterministic block code equals the single-letter
expected distortion of its time-sharing average channel. -/
theorem codeDistortion_eq_expectedDistortion_avgChannel {X : Type*} [Fintype X] {n M : ℕ}
    (p : PMF X) (d : X → X → ℝ) (code : DeterministicCode X n M) (hn : 0 < n) :
    codeDistortion p d code = expectedDistortion p (avgChannel p code hn) d := by
  classical
  rw [expectedDistortion_def]
  have hstep : ∑ x : X, ∑ y : X, (p x).toReal * (avgChannel p code hn x y).toReal * d x y =
      (1 / (n : ℝ)) * ∑ i : Fin n, expectedDistortion p (coordChannel p code i) d := by
    simp_rw [toReal_avgChannel_apply, expectedDistortion_def, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hstep, codeDistortion_def]
  have hcoord : ∀ i : Fin n,
      expectedDistortion p (coordChannel p code i) d =
        ∑ ω : Fin n → X, ((PMF.pi fun _ : Fin n ↦ p) ω).toReal *
          d (ω i) (code.dec (code.enc ω) i) := fun i ↦ by
    rw [expectedDistortion_def]
    simp_rw [joint_coordChannel_toReal, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext y
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hinner : ∑ y : X, ∑ x : X,
          (if ω i = x ∧ code.dec (code.enc ω) i = y then
            ((PMF.pi fun _ : Fin n ↦ p) ω).toReal else 0) * d x y =
        ((PMF.pi fun _ : Fin n ↦ p) ω).toReal * d (ω i) (code.dec (code.enc ω) i) := by
      rw [Finset.sum_eq_single (code.dec (code.enc ω) i)]
      · rw [Finset.sum_eq_single (ω i)]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy
        exact Finset.sum_eq_zero fun x _ ↦ by simp [hy.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hinner
  simp_rw [hcoord, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]; ring

private def pmfFinMix {X : Type*} {m : ℕ} (w : Fin m → ℝ≥0) (hw : ∑ i : Fin m, w i = 1)
    (q : Fin m → PMF X) : PMF X :=
  (PMF.ofFintype (fun i : Fin m ↦ (w i : ℝ≥0∞)) (by exact_mod_cast hw)).bind q

private lemma pmfFinMix_convex_le {X : Type*} {F : PMF X → ℝ≥0∞}
    (hconv : ∀ (q₀ q₁ : PMF X) {a b : ℝ≥0} (hab : a + b = 1),
      F (q₀.mix hab q₁) ≤ (a : ℝ≥0∞) * F q₀ + (b : ℝ≥0∞) * F q₁) :
    ∀ {m : ℕ} (_ : 0 < m) (w : Fin m → ℝ≥0) (hw : ∑ i : Fin m, w i = 1) (q : Fin m → PMF X),
      F (pmfFinMix w hw q) ≤ ∑ i : Fin m, (w i : ℝ≥0∞) * F (q i)
  | 0, hm, _, _, _ => absurd hm (lt_irrefl 0)
  | 1, _, w, hw, q => by
    have hw0 : w 0 = 1 := by simpa using hw
    have heq : pmfFinMix w hw q = q 0 := by
      ext x
      rw [pmfFinMix, PMF.bind_apply, tsum_fintype]
      simp [hw0]
    rw [heq]; simp [hw0]
  | k + 2, _, w, hw, q => by
    set a : ℝ≥0 := w 0
    set b : ℝ≥0 := ∑ i : Fin (k + 1), w i.succ
    have hab : a + b = 1 := by simpa [a, b, Fin.sum_univ_succ] using hw
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by simpa [hb0] using hab
      have hws : ∀ i : Fin (k + 1), w i.succ = 0 := fun i ↦
        (Finset.sum_eq_zero_iff.mp hb0) i (Finset.mem_univ i)
      have heq : pmfFinMix w hw q = q 0 := by
        ext x
        rw [pmfFinMix, PMF.bind_apply, tsum_fintype, Fin.sum_univ_succ]
        simp [a, ha1, hws]
      rw [heq, Fin.sum_univ_succ]
      simp [a, ha1, hws]
    · set w' : Fin (k + 1) → ℝ≥0 := fun i ↦ w i.succ / b
      have hw' : ∑ i : Fin (k + 1), w' i = 1 := by
        simp only [w', ← Finset.sum_div, b, div_self hb0]
      have hmix : pmfFinMix w hw q = (q 0).mix hab (pmfFinMix w' hw' fun i ↦ q i.succ) := by
        ext x
        rw [pmfFinMix, PMF.bind_apply, tsum_fintype, Fin.sum_univ_succ, PMF.mix_apply,
          pmfFinMix, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [PMF.ofFintype_apply, w']
        rw [← mul_assoc, ← ENNReal.coe_mul, mul_div_cancel₀ _ hb0]
      rw [hmix]
      calc F ((q 0).mix hab (pmfFinMix w' hw' fun i ↦ q i.succ))
          ≤ (a : ℝ≥0∞) * F (q 0) + (b : ℝ≥0∞) * F (pmfFinMix w' hw' fun i ↦ q i.succ) :=
            hconv _ _ hab
        _ ≤ (a : ℝ≥0∞) * F (q 0) +
              (b : ℝ≥0∞) * ∑ i : Fin (k + 1), (w' i : ℝ≥0∞) * F (q i.succ) :=
            add_le_add_right
              (mul_le_mul_right (pmfFinMix_convex_le hconv (Nat.succ_pos k) w' hw' _) _) _
        _ = ∑ i : Fin (k + 2), (w i : ℝ≥0∞) * F (q i) := by
            rw [Finset.mul_sum]
            conv_rhs => rw [Fin.sum_univ_succ]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← mul_assoc, ← ENNReal.coe_mul, mul_div_cancel₀ _ hb0]

private lemma channelFinMix_mutualInfo_le {X Y : Type*} [Fintype X] [Fintype Y] (p : PMF X) :
    ∀ {m : ℕ} (_ : 0 < m) (w : Fin m → ℝ≥0) (hw : ∑ i : Fin m, w i = 1)
      (Q : Fin m → X → PMF Y),
      mutualInfo p (fun x ↦ pmfFinMix w hw fun i ↦ Q i x) ≤
        ∑ i : Fin m, (w i : ℝ) * mutualInfo p (Q i)
  | 0, hm, _, _, _ => absurd hm (lt_irrefl 0)
  | 1, _, w, hw, Q => by
    have hw0 : w 0 = 1 := by simpa using hw
    have heq : (fun x ↦ pmfFinMix w hw fun i ↦ Q i x) = Q 0 := by
      funext x; ext y
      rw [pmfFinMix, PMF.bind_apply, tsum_fintype]
      simp [hw0]
    rw [heq]; simp [hw0]
  | k + 2, _, w, hw, Q => by
    set a : ℝ≥0 := w 0
    set b : ℝ≥0 := ∑ i : Fin (k + 1), w i.succ
    have hab : a + b = 1 := by simpa [a, b, Fin.sum_univ_succ] using hw
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by simpa [hb0] using hab
      have hws : ∀ i : Fin (k + 1), w i.succ = 0 := fun i ↦
        (Finset.sum_eq_zero_iff.mp hb0) i (Finset.mem_univ i)
      have heq : (fun x ↦ pmfFinMix w hw fun i ↦ Q i x) = Q 0 := by
        funext x; ext y
        rw [pmfFinMix, PMF.bind_apply, tsum_fintype, Fin.sum_univ_succ]
        simp [a, ha1, hws]
      rw [heq, Fin.sum_univ_succ]
      simp [a, ha1, hws]
    · set w' : Fin (k + 1) → ℝ≥0 := fun i ↦ w i.succ / b
      have hw' : ∑ i : Fin (k + 1), w' i = 1 := by
        simp only [w', ← Finset.sum_div, b, div_self hb0]
      have hmix : (fun x ↦ pmfFinMix w hw fun i ↦ Q i x) =
          channelMix hab (Q 0) (fun x ↦ pmfFinMix w' hw' fun i ↦ Q i.succ x) := by
        funext x; ext y
        rw [channelMix_apply, PMF.mix_apply, pmfFinMix, PMF.bind_apply, tsum_fintype,
          Fin.sum_univ_succ, pmfFinMix, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [PMF.ofFintype_apply, w']
        rw [← mul_assoc, ← ENNReal.coe_mul, mul_div_cancel₀ _ hb0]
      rw [hmix]
      calc mutualInfo p (channelMix hab (Q 0) (fun x ↦ pmfFinMix w' hw' fun i ↦ Q i.succ x))
          ≤ (a : ℝ) * mutualInfo p (Q 0) +
              (b : ℝ) * mutualInfo p (fun x ↦ pmfFinMix w' hw' fun i ↦ Q i.succ x) :=
            mutualInfo_channelMix_le hab p _ _
        _ ≤ (a : ℝ) * mutualInfo p (Q 0) +
              (b : ℝ) * ∑ i : Fin (k + 1), (w' i : ℝ) * mutualInfo p (Q i.succ) :=
            add_le_add_right (mul_le_mul_of_nonneg_left
              (channelFinMix_mutualInfo_le p (Nat.succ_pos k) w' hw' _) b.coe_nonneg) _
        _ = ∑ i : Fin (k + 2), (w i : ℝ) * mutualInfo p (Q i) := by
            rw [Finset.mul_sum]
            conv_rhs => rw [Fin.sum_univ_succ]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hbR : (b : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hb0
            simp only [w', NNReal.coe_div]
            field_simp [hbR]

/-- For a divergence convex in its second argument, the perception divergence of the time-sharing
average channel is bounded by the block code's per-symbol perception divergence. -/
theorem div_inducedMarginal_avgChannel_le_codeDivergence {X : Type*} [Finite X] {n M : ℕ}
    (p : PMF X) {D_div : PMF X → PMF X → ℝ≥0∞} (hconv : IsConvexInSecondArg D_div p)
    (code : DeterministicCode X n M) (hn : 0 < n) :
    D_div p (inducedMarginal p (avgChannel p code hn)) ≤ codeDivergence p D_div code := by
  have : Fintype X := Fintype.ofFinite X
  set w : Fin n → ℝ≥0 := fun _ ↦ ((n : ℝ≥0))⁻¹
  have hw : ∑ i : Fin n, w i = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
  have hmarg : inducedMarginal p (avgChannel p code hn) =
      pmfFinMix w hw (fun i ↦ coordMarginal p code i) := by
    ext y
    rw [inducedMarginal_def, avgChannel_def, PMF.bind_apply, tsum_fintype, pmfFinMix,
      PMF.bind_apply, tsum_fintype]
    simp_rw [PMF.bind_apply, tsum_fintype, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← inducedMarginal_coordChannel p code i, inducedMarginal_def, PMF.bind_apply, tsum_fintype,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hw_eq : (w i : ℝ≥0∞) = uniformFinPMF hn i := by
      simp [w, uniformFinPMF_apply, ENNReal.coe_inv (Nat.cast_ne_zero.mpr hn.ne')]
    rw [PMF.ofFintype_apply, hw_eq]; ring
  rw [hmarg, codeDivergence_def, div_eq_mul_inv, mul_comm, Finset.mul_sum]
  refine (pmfFinMix_convex_le
    (fun q₀ q₁ _ _ hab ↦ (isConvexInSecondArg_iff D_div p).mp hconv q₀ q₁ hab)
    hn w hw _).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [w, ENNReal.coe_inv (Nat.cast_ne_zero.mpr hn.ne')]

/-- Convexity of mutual information gives $I(p, \bar{Q}) \le \frac{1}{n} \sum_{i=1}^n I(p, Q_i)$. -/
theorem mutualInfo_avgChannel_le_avg {X : Type*} [Fintype X] {n M : ℕ} (p : PMF X)
    (code : DeterministicCode X n M) (hn : 0 < n) :
    mutualInfo p (avgChannel p code hn) ≤
      (1 / (n : ℝ)) * ∑ i : Fin n, mutualInfo p (coordChannel p code i) := by
  set w : Fin n → ℝ≥0 := fun _ ↦ ((n : ℝ≥0))⁻¹
  have hw : ∑ i : Fin n, w i = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
  have heq : avgChannel p code hn = fun x ↦ pmfFinMix w hw fun i ↦ coordChannel p code i x := by
    funext x; ext y
    rw [avgChannel_def, PMF.bind_apply, tsum_fintype, pmfFinMix, PMF.bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [w, uniformFinPMF_apply, ENNReal.coe_inv (Nat.cast_ne_zero.mpr hn.ne')]
  rw [heq]
  refine (channelFinMix_mutualInfo_le p hn w hw (fun i ↦ coordChannel p code i)).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [w, one_div]

/-- Information-theoretic converse bound: for any deterministic block code of length `n` and
codebook size `M ≥ 1`, the sum of single-letter coordinate mutual informations is at most
$\log M$ (proved directly via the discrete Gibbs inequality). -/
theorem sum_mutualInfo_coordChannel_le_log_card {X : Type*} [Fintype X] {n M : ℕ}
    (_hn : 0 < n) (hM : 0 < M) (p : PMF X) (code : DeterministicCode X n M) :
    ∑ i : Fin n, mutualInfo p (coordChannel p code i) ≤ Real.log (M : ℝ) := by
  classical
  let μ := PMF.pi fun _ : Fin n ↦ p
  let q : Fin n → PMF X := fun i ↦ coordMarginal p code i
  let J : Fin n → X → X → ℝ := fun i x y ↦ (p x).toReal * (coordChannel p code i x y).toReal
  let r : Fin M → (Fin n → X) → ℝ := fun m ω ↦
    ∏ i : Fin n,
      if (q i (code.dec m i)).toReal = 0 then 0
      else J i (ω i) (code.dec m i) / (q i (code.dec m i)).toReal
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hJ_eq : ∀ i x y, J i x y =
      ∑ ω : Fin n → X, if ω i = x ∧ code.dec (code.enc ω) i = y then (μ ω).toReal else 0 :=
    fun i x y ↦ joint_coordChannel_toReal p code i x y
  have hJ_sum : ∀ i y, ∑ x : X, J i x y = (q i y).toReal := fun i y ↦ by
    simp only [J, q, ← inducedMarginal_coordChannel p code i, toReal_inducedMarginal_apply]
  have hr_nonneg : ∀ m ω, 0 ≤ r m ω := fun m ω ↦
    Finset.prod_nonneg fun i _ ↦ by
      split_ifs
      · exact le_rfl
      · exact div_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          ENNReal.toReal_nonneg
  have hr_sum_le : ∀ m : Fin M, ∑ ω : Fin n → X, r m ω ≤ 1 := fun m ↦ by
    have hps : ∑ ω : Fin n → X, r m ω = ∏ i : Fin n, ∑ x : X,
        (if (q i (code.dec m i)).toReal = 0 then 0
          else J i x (code.dec m i) / (q i (code.dec m i)).toReal) := by
      dsimp only [r]
      exact (Fintype.prod_sum fun i x ↦
        if (q i (code.dec m i)).toReal = 0 then 0
        else J i x (code.dec m i) / (q i (code.dec m i)).toReal).symm
    rw [hps]
    have hprod_le : ∀ s : Finset (Fin n),
        (∏ i ∈ s, ∑ x : X, if (q i (code.dec m i)).toReal = 0 then 0
          else J i x (code.dec m i) / (q i (code.dec m i)).toReal) ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi]
        have hterm0 : 0 ≤ ∑ x : X, if (q i (code.dec m i)).toReal = 0 then 0
            else J i x (code.dec m i) / (q i (code.dec m i)).toReal :=
          Finset.sum_nonneg fun x _ ↦ by
            split_ifs
            · exact le_rfl
            · exact div_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                ENNReal.toReal_nonneg
        have hterm1 : (∑ x : X, if (q i (code.dec m i)).toReal = 0 then 0
            else J i x (code.dec m i) / (q i (code.dec m i)).toReal) ≤ 1 := by
          split_ifs with hq0
          · simp
          · rw [← Finset.sum_div, hJ_sum, div_self hq0]
        have hprod0 : 0 ≤ ∏ j ∈ s, ∑ x : X, if (q j (code.dec m j)).toReal = 0 then 0
            else J j x (code.dec m j) / (q j (code.dec m j)).toReal :=
          Finset.prod_nonneg fun j _ ↦ Finset.sum_nonneg fun x _ ↦ by
            split_ifs
            · exact le_rfl
            · exact div_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                ENNReal.toReal_nonneg
        nlinarith
    exact hprod_le Finset.univ
  have hMI_eq : ∑ i : Fin n, mutualInfo p (coordChannel p code i) - Real.log (M : ℝ) =
      ∑ ω : Fin n → X, (μ ω).toReal *
        ((∑ i : Fin n, Real.log ((coordChannel p code i (ω i) (code.dec (code.enc ω) i)).toReal /
            (q i (code.dec (code.enc ω) i)).toReal)) - Real.log (M : ℝ)) := by
    have h1 : ∀ i : Fin n, mutualInfo p (coordChannel p code i) =
        ∑ ω : Fin n → X, (μ ω).toReal *
          Real.log ((coordChannel p code i (ω i) (code.dec (code.enc ω) i)).toReal /
            (q i (code.dec (code.enc ω) i)).toReal) := fun i ↦ by
      rw [mutualInfo_def]
      simp_rw [inducedMarginal_coordChannel p code i, show ∀ x y,
          (p x).toReal * (coordChannel p code i x y).toReal = J i x y from fun _ _ ↦ rfl,
        hJ_eq, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext y
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [Finset.sum_eq_single (code.dec (code.enc ω) i)]
      · rw [Finset.sum_eq_single (ω i)]
        · simp [q]
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy; exact Finset.sum_eq_zero fun x _ ↦ by simp [hy.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      PMF.sum_toReal_eq_one, one_mul]
  have hpoint : ∀ ω : Fin n → X,
      (μ ω).toReal *
          ((∑ i : Fin n, Real.log ((coordChannel p code i (ω i) (code.dec (code.enc ω) i)).toReal /
              (q i (code.dec (code.enc ω) i)).toReal)) - Real.log (M : ℝ)) ≤
        r (code.enc ω) ω / (M : ℝ) - (μ ω).toReal := fun ω ↦ by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := μ ω)) with hμ0 | hμ_pos
    · rw [← hμ0, zero_mul, sub_zero]
      exact div_nonneg (hr_nonneg _ _) hM_pos.le
    · have hp_pos : ∀ i : Fin n, 0 < (p (ω i)).toReal := fun i ↦ by
        by_contra hle
        have hp0 : (p (ω i)).toReal = 0 := le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg
        have : (μ ω).toReal = 0 := by
          rw [toReal_pi_apply]; exact Finset.prod_eq_zero (Finset.mem_univ i) hp0
        exact hμ_pos.ne' this
      have hJ_pos : ∀ i : Fin n, 0 < J i (ω i) (code.dec (code.enc ω) i) := fun i ↦ by
        rw [hJ_eq]
        exact lt_of_lt_of_le hμ_pos (by
          simpa using Finset.single_le_sum (f := fun τ : Fin n → X ↦
            if τ i = ω i ∧ code.dec (code.enc τ) i = code.dec (code.enc ω) i then
              (μ τ).toReal else 0)
            (fun τ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
            (Finset.mem_univ ω))
      have hq_pos : ∀ i : Fin n, 0 < (q i (code.dec (code.enc ω) i)).toReal := fun i ↦ by
        rw [← hJ_sum]
        exact lt_of_lt_of_le (hJ_pos i) (Finset.single_le_sum
          (f := fun x ↦ J i x (code.dec (code.enc ω) i))
          (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (Finset.mem_univ (ω i)))
      have hch_pos : ∀ i : Fin n,
          0 < (coordChannel p code i (ω i) (code.dec (code.enc ω) i)).toReal := fun i ↦ by
        have h := hJ_pos i
        exact pos_of_mul_pos_right h (hp_pos i).le
      have hratio : r (code.enc ω) ω / ((M : ℝ) * (μ ω).toReal) =
          (∏ i : Fin n, (coordChannel p code i (ω i) (code.dec (code.enc ω) i)).toReal /
            (q i (code.dec (code.enc ω) i)).toReal) / (M : ℝ) := by
        have hreq : r (code.enc ω) ω =
            (μ ω).toReal * ∏ i : Fin n,
              (coordChannel p code i (ω i) (code.dec (code.enc ω) i)).toReal /
                (q i (code.dec (code.enc ω) i)).toReal := by
          dsimp only [r, μ]
          rw [toReal_pi_apply, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hq_pos i).ne']
          simp only [J]; ring
        rw [hreq]; field_simp [hM_pos.ne', hμ_pos.ne']
      have hprod_pos : 0 < ∏ i : Fin n,
          (coordChannel p code i (ω i) (code.dec (code.enc ω) i)).toReal /
            (q i (code.dec (code.enc ω) i)).toReal :=
        Finset.prod_pos fun i _ ↦ div_pos (hch_pos i) (hq_pos i)
      have hlog_eq : Real.log (r (code.enc ω) ω / ((M : ℝ) * (μ ω).toReal)) =
          (∑ i : Fin n, Real.log ((coordChannel p code i (ω i) (code.dec (code.enc ω) i)).toReal /
            (q i (code.dec (code.enc ω) i)).toReal)) - Real.log (M : ℝ) := by
        rw [hratio, Real.log_div hprod_pos.ne' hM_pos.ne',
          Real.log_prod fun i _ ↦ (div_pos (hch_pos i) (hq_pos i)).ne']
      have hgibbs := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (hratio ▸ div_pos hprod_pos hM_pos)) hμ_pos.le
      rw [hlog_eq] at hgibbs
      have hrhs_eq : (μ ω).toReal * (r (code.enc ω) ω / ((M : ℝ) * (μ ω).toReal) - 1) =
          r (code.enc ω) ω / (M : ℝ) - (μ ω).toReal := by
        field_simp [hM_pos.ne', hμ_pos.ne']
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun ω _ ↦ hpoint ω
  rw [← hMI_eq, Finset.sum_sub_distrib, ← Finset.sum_div, PMF.sum_toReal_eq_one] at hsum
  have hbound : ∑ ω : Fin n → X, r (code.enc ω) ω ≤ (M : ℝ) := by
    calc ∑ ω : Fin n → X, r (code.enc ω) ω
        ≤ ∑ ω : Fin n → X, ∑ m : Fin M, r m ω :=
          Finset.sum_le_sum fun ω _ ↦ Finset.single_le_sum (fun m _ ↦ hr_nonneg m ω)
            (Finset.mem_univ (code.enc ω))
      _ = ∑ m : Fin M, ∑ ω : Fin n → X, r m ω := Finset.sum_comm
      _ ≤ ∑ _m : Fin M, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ hr_sum_le m
      _ = (M : ℝ) := by simp
  have hdiv : (∑ ω : Fin n → X, r (code.enc ω) ω) / (M : ℝ) ≤ 1 := by
    rw [div_le_one hM_pos]; exact hbound
  linarith

/-- Any `(D, P)`-achievable rate `R` upper-bounds `rdpf p d D_div (D + ε) (P + ε)` up to `ε`. -/
theorem rdpf_add_le_of_isAchievableRate {X : Type*} [Fintype X] {p : PMF X} {d : X → X → ℝ}
    {D_div : PMF X → PMF X → ℝ≥0∞} (hconv : IsConvexInSecondArg D_div p) {D P R : ℝ}
    (hach : IsAchievableRate p d D_div D P R) {ε : ℝ} (hε : 0 < ε) :
    rdpf p d D_div (D + ε) (P + ε) ≤ R + ε := by
  rw [isAchievableRate_def] at hach
  obtain ⟨N, hN, hcode⟩ := hach ε hε
  obtain ⟨M, hM, code, hrate, hdist, hdiv⟩ := hcode N le_rfl
  have hNpos : 0 < N := by omega
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hfeas : avgChannel p code hNpos ∈ feasibleSet p d D_div (D + ε) (P + ε) := by
    rw [mem_feasibleSet_iff]
    exact ⟨(codeDistortion_eq_expectedDistortion_avgChannel p d code hNpos).symm.trans_le hdist,
      (div_inducedMarginal_avgChannel_le_codeDivergence p hconv code hNpos).trans hdiv⟩
  have hlogM : Real.log (M : ℝ) ≤ (N : ℝ) * (R + ε) := by
    have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    calc Real.log (M : ℝ) ≤ Real.log (Real.exp ((N : ℝ) * (R + ε))) :=
          Real.log_le_log hMposR hrate
      _ = (N : ℝ) * (R + ε) := Real.log_exp _
  calc rdpf p d D_div (D + ε) (P + ε)
      ≤ mutualInfo p (avgChannel p code hNpos) := rdpf_le_of_mem_feasibleSet hfeas
    _ ≤ (1 / (N : ℝ)) * ∑ i : Fin N, mutualInfo p (coordChannel p code i) :=
        mutualInfo_avgChannel_le_avg p code hNpos
    _ ≤ (1 / (N : ℝ)) * Real.log (M : ℝ) :=
        mul_le_mul_of_nonneg_left
          (sum_mutualInfo_coordChannel_le_log_card hNpos (by omega) p code) (by positivity)
    _ ≤ (1 / (N : ℝ)) * ((N : ℝ) * (R + ε)) :=
        mul_le_mul_of_nonneg_left hlogM (by positivity)
    _ = R + ε := by field_simp [hNposR.ne']

/-- **Single-letter converse (Theorem 1, lower bound)**: at any interior feasible point `(D, P)`
with `0 < P` and convex divergence `D_div p ·`, the information-theoretic RDPF lower-bounds the
operational deterministic-coding RDPF. -/
theorem rdpf_le_operationalRDPF {X : Type*} [Fintype X] {p : PMF X} {d : X → X → ℝ}
    {D_div : PMF X → PMF X → ℝ≥0∞} (hconv : IsConvexInSecondArg D_div p)
    {D₀ P₀ D P : ℝ} (hne₀ : (feasibleSet p d D_div D₀ P₀).Nonempty)
    (hD : D₀ < D) (hP : P₀ < P) (hPpos : 0 < P)
    (hne_ach : ({R | IsAchievableRate p d D_div D P R}).Nonempty) :
    rdpf p d D_div D P ≤ operationalRDPF p d D_div D P := by
  rw [operationalRDPF_def]
  refine le_csInf hne_ach fun R hR ↦ ?_
  have ht1 := rdpf_tendsto_add_right hconv hne₀ hD hP hPpos
  have ht2 : Tendsto (fun ε : ℝ ↦ R + ε) (𝓝[>] 0) (𝓝 R) := by
    simpa only [add_zero, id_eq] using
      ((tendsto_const_nhds (x := R)).add
        (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto ht1 ht2
    (eventually_nhdsWithin_of_forall fun ε hε ↦ rdpf_add_le_of_isAchievableRate hconv hR hε)

/-- Every achievable rate is non-negative. -/
theorem nonneg_of_isAchievableRate {X : Type*} [Fintype X] {p : PMF X} {d : X → X → ℝ}
    {D_div : PMF X → PMF X → ℝ≥0∞} {D P R : ℝ}
    (hach : IsAchievableRate p d D_div D P R) : 0 ≤ R := by
  rw [isAchievableRate_def] at hach
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN, hcode⟩ := hach ε hε
  obtain ⟨M, hM, _, hrate, _, _⟩ := hcode N le_rfl
  have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hexp : (0 : ℝ) ≤ (N : ℝ) * (R + ε) := by
    rw [← Real.exp_le_exp, Real.exp_zero]; exact h1.trans hrate
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRε : 0 ≤ R + ε := nonneg_of_mul_nonneg_right hexp hNpos
  linarith

/-- The operational RDPF is always non-negative. -/
theorem operationalRDPF_nonneg {X : Type*} [Fintype X] (p : PMF X) (d : X → X → ℝ)
    (D_div : PMF X → PMF X → ℝ≥0∞) (D P : ℝ) :
    0 ≤ operationalRDPF p d D_div D P := by
  rw [operationalRDPF_def]
  exact Real.sInf_nonneg fun _ hR ↦ nonneg_of_isAchievableRate hR

/-- Zero-rate equality: whenever a deterministic constant reconstruction `PMF.pure x₀` is
`(D, P)`-feasible, `operationalRDPF p d D_div D P = rdpf p d D_div D P` (both equal `0`), with
no entropy or convexity hypothesis required. -/
theorem operationalRDPF_eq_rdpf_zero {X : Type*} [Fintype X] {p : PMF X} {d : X → X → ℝ}
    {D_div : PMF X → PMF X → ℝ≥0∞} {D P : ℝ} {x₀ : X}
    (hfeas : (fun _ : X ↦ PMF.pure x₀) ∈ feasibleSet p d D_div D P) :
    operationalRDPF p d D_div D P = rdpf p d D_div D P := by
  rw [mem_feasibleSet_iff, inducedMarginal_constChannel] at hfeas
  have hach0 : IsAchievableRate p d D_div D P 0 := by
    rw [isAchievableRate_def]
    intro ε hε
    refine ⟨1, le_rfl, fun n hn ↦ ⟨1, le_rfl, ⟨fun _ ↦ ⟨0, Nat.one_pos⟩, fun _ _ ↦ x₀⟩, ?_, ?_, ?_⟩⟩
    · simp only [Nat.cast_one, zero_add]
      exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) hε.le)
    · have hdist : codeDistortion p d (⟨fun _ ↦ ⟨0, Nat.one_pos⟩, fun _ _ ↦ x₀⟩ :
          DeterministicCode X n 1) = expectedDistortion p (fun _ ↦ PMF.pure x₀) d := by
        rw [codeDistortion_eq_expectedDistortion_avgChannel p d _ (by omega)]
        congr 1
        funext x; ext y
        rw [avgChannel_def, PMF.bind_apply, tsum_fintype]
        have hconst : ∀ i : Fin n, coordChannel p
            (⟨fun _ ↦ ⟨0, Nat.one_pos⟩, fun _ _ ↦ x₀⟩ : DeterministicCode X n 1) i x y =
            PMF.pure x₀ y := fun i ↦ by
          rw [coordChannel_def, PMF.map_apply, PMF.pure_apply]
          simp only
          split_ifs with hy
          · exact (PMF.pi fun _ : Fin n ↦ p).tsum_coe
          · simp
        have hsum1 : ∑ i : Fin n, uniformFinPMF (by omega : 0 < n) i = 1 := by
          simpa only [tsum_fintype] using (uniformFinPMF (by omega : 0 < n)).tsum_coe
        simp_rw [hconst]
        rw [← Finset.sum_mul, hsum1, one_mul]
      linarith [hfeas.1]
    · have hcm : ∀ i : Fin n, coordMarginal p
          (⟨fun _ ↦ ⟨0, Nat.one_pos⟩, fun _ _ ↦ x₀⟩ : DeterministicCode X n 1) i = PMF.pure x₀ := by
        intro i; ext y
        rw [coordMarginal_def, PMF.map_apply, PMF.pure_apply]
        simp only
        split_ifs with hy
        · exact (PMF.pi fun _ : Fin n ↦ p).tsum_coe
        · simp
      rw [codeDivergence_def]
      simp_rw [hcm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        div_eq_mul_inv, mul_comm, ← mul_assoc,
        ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top n),
        one_mul]
      exact hfeas.2.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hop0 : operationalRDPF p d D_div D P = 0 :=
    le_antisymm (by
      rw [operationalRDPF_def]
      exact csInf_le ⟨0, fun _ h ↦ nonneg_of_isAchievableRate h⟩ hach0)
      (operationalRDPF_nonneg p d D_div D P)
  have hrdpf0 : rdpf p d D_div D P = 0 :=
    le_antisymm ((rdpf_le_of_mem_feasibleSet (by
      rw [mem_feasibleSet_iff, inducedMarginal_constChannel]; exact hfeas)).trans_eq
      (mutualInfo_constChannel p (PMF.pure x₀))) (rdpf_nonneg p d D_div D P)
  rw [hop0, hrdpf0]

end SingleLetterConverse

/-! ### Section 2: Zero-entropy $f$-divergence counterexample for Theorem 1 -/

section ZeroEntropyCounterexample

/-- Binary distortion used in the zero-entropy counterexample to unconditioned Theorem 1. -/
def thm1CounterexampleDistortion (x xh : Bool) : ℝ :=
  if x = false ∧ xh = false then 1 else 0

@[simp]
theorem thm1CounterexampleDistortion_apply (x xh : Bool) :
    thm1CounterexampleDistortion x xh = if x = false ∧ xh = false then 1 else 0 := by rfl

/-- For the degenerate source `PMF.pure false` with squared Hellinger $f$-divergence and
`(D, P) = (5/8, 5/8)`, the information-theoretic RDPF vanishes. -/
theorem thm1_counterexample_fRdpf_eq_zero :
    fRdpf (PMF.pure false) thm1CounterexampleDistortion (fun t ↦ (Real.sqrt t - 1) ^ 2)
      (5 / 8) (5 / 8) = 0 := by
  let qUnif : PMF Bool := PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) (by
    rw [Fintype.sum_bool, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])
  have hqUnif_toReal : ∀ b : Bool, (qUnif b).toReal = 1 / 2 := fun b ↦ by
    simp [qUnif, ENNReal.toReal_inv]
  have hfeas : (fun _ : Bool ↦ qUnif) ∈
      fFeasibleSet (PMF.pure false) thm1CounterexampleDistortion
        (fun t ↦ (Real.sqrt t - 1) ^ 2) (5 / 8) (5 / 8) := by
    rw [mem_fFeasibleSet_iff, inducedMarginal_constChannel]
    refine ⟨?_, ?_⟩
    · rw [expectedDistortion_def, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      simp [hqUnif_toReal]; norm_num
    · rw [pmfCsiszarFDiv_sqrt_sub_one_sq, Fintype.sum_bool]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero,
        Real.sqrt_zero, ENNReal.toReal_one, Real.sqrt_one, hqUnif_toReal, zero_sub, neg_sq]
      have hsq : (Real.sqrt (1 / 2 : ℝ)) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
      have hsqrt_ge : (11 / 16 : ℝ) ≤ Real.sqrt (1 / 2 : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 16)]
        exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith
  rw [fRdpf_def]
  exact le_antisymm
    ((rdpf_le_of_mem_feasibleSet (by simpa [fFeasibleSet_def] using hfeas)).trans_eq
      (mutualInfo_constChannel (PMF.pure false) qUnif))
    (rdpf_nonneg _ _ _ _ _)

/-- For the degenerate source `PMF.pure false` with squared Hellinger $f$-divergence and
`(D, P) = (5/8, 5/8)`, no finite rate is achievable by deterministic block codes because every
deterministic code satisfies `2 * Δ + Φ = 2`. -/
theorem thm1_counterexample_no_achievable_rate (R : ℝ) :
    ¬ IsAchievableRate (PMF.pure false) thm1CounterexampleDistortion
        (pmfCsiszarFDiv (fun t ↦ (Real.sqrt t - 1) ^ 2)) (5 / 8) (5 / 8) R := by
  intro hach
  rw [isAchievableRate_def] at hach
  obtain ⟨N, hN, hcode⟩ := hach (1 / 32) (by norm_num)
  obtain ⟨M, _, code, _, hdist, hdiv⟩ := hcode N le_rfl
  let ω₀ : Fin N → Bool := fun _ ↦ false
  have hpi : ∀ ω : Fin N → Bool,
      (PMF.pi fun _ : Fin N ↦ PMF.pure false) ω = if ω = ω₀ then 1 else 0 := fun ω ↦ by
    rw [PMF.pi_apply]
    by_cases h : ω = ω₀
    · subst h; simp [ω₀]
    · obtain ⟨i, hi⟩ : ∃ i : Fin N, ω i ≠ false := by
        by_contra hall; push Not at hall; exact h (funext hall)
      simp only [h, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [PMF.pure_apply, hi])
  let y : Fin N → Bool := code.dec (code.enc ω₀)
  have hdist_eq : codeDistortion (PMF.pure false) thm1CounterexampleDistortion code =
      (∑ i : Fin N, thm1CounterexampleDistortion false (y i)) / (N : ℝ) := by
    rw [codeDistortion_def, Finset.sum_eq_single ω₀]
    · simp [hpi, ω₀, y]
    · intro ω _ hne; simp [hpi ω, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcm : ∀ i : Fin N, coordMarginal (PMF.pure false) code i = PMF.pure (y i) := fun i ↦ by
    ext b
    rw [coordMarginal_def, PMF.map_apply, tsum_fintype, Finset.sum_eq_single ω₀]
    · simp [hpi, y, PMF.pure_apply]
    · intro ω _ hne; simp [hpi ω, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hhell : ∀ b : Bool,
      pmfCsiszarFDiv (fun t ↦ (Real.sqrt t - 1) ^ 2) (PMF.pure false) (PMF.pure b) =
        ENNReal.ofReal (if b = false then 0 else 2) := fun b ↦ by
    rw [pmfCsiszarFDiv_sqrt_sub_one_sq, Fintype.sum_bool]
    cases b <;> simp [PMF.pure_apply]; norm_num
  have hdiv_eq : codeDivergence (PMF.pure false)
        (pmfCsiszarFDiv (fun t ↦ (Real.sqrt t - 1) ^ 2)) code =
      ENNReal.ofReal ((∑ i : Fin N, if y i = false then (0 : ℝ) else 2) / (N : ℝ)) := by
    rw [codeDivergence_def]
    simp_rw [hcm, hhell]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by split_ifs <;> norm_num),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (by omega))]
  rw [hdiv_eq, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hdiv
  have hsum2 : 2 * (∑ i : Fin N, thm1CounterexampleDistortion false (y i)) +
      (∑ i : Fin N, if y i = false then (0 : ℝ) else 2) = 2 * (N : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hpt : ∀ i : Fin N, 2 * thm1CounterexampleDistortion false (y i) +
        (if y i = false then (0 : ℝ) else 2) = 2 := fun i ↦ by
      cases h : y i <;> simp
    simp_rw [hpt]; simp [mul_comm]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcomb : 2 * codeDistortion (PMF.pure false) thm1CounterexampleDistortion code +
      (∑ i : Fin N, if y i = false then (0 : ℝ) else 2) / (N : ℝ) = 2 := by
    rw [hdist_eq, show 2 * ((∑ i : Fin N, thm1CounterexampleDistortion false (y i)) / (N : ℝ)) +
        (∑ i : Fin N, if y i = false then (0 : ℝ) else 2) / (N : ℝ) =
        (2 * (∑ i : Fin N, thm1CounterexampleDistortion false (y i)) +
          (∑ i : Fin N, if y i = false then (0 : ℝ) else 2)) / (N : ℝ) by ring,
      hsum2, mul_div_cancel_right₀ _ hNpos.ne']
  linarith

end ZeroEntropyCounterexample

end Papers.arxiv_2305_04604
end
