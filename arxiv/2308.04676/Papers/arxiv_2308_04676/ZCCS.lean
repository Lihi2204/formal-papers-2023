module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyang Xiao, Xiwang Cao, "New
   Constructions of Mutually Orthogonal Complementary Sets and Z-Complementary Code Sets Based
   on Extended Boolean Functions", arXiv:2308.04676 (v1), https://arxiv.org/abs/2308.04676v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04676.CCC

/-!
# Constructions of Optimal ZCCSs (`arXiv:2308.04676v1`, Theorem 4.2 & Remark 4.3)

This module formalizes the optimal $Z$-Complementary Code Set (ZCCS) construction and its
optimality and $v = 0$ specialization properties from Section 4 of Hongyang Xiao and Xiwang Cao,
*"New Constructions of Mutually Orthogonal Complementary Sets and Z-Complementary Code Sets Based
on Extended Boolean Functions"* (`arXiv:2308.04676v1`).

## Main declarations

* `Papers.arxiv_2308_04676.zccsBaseEBF`, `Papers.arxiv_2308_04676.zccsMemberEBF`,
  `Papers.arxiv_2308_04676.zccsCodeSet`: extended Boolean function generators and sequence-set
  collection $\{\mathcal{F}^0, \dots, \mathcal{F}^{q^{v+d}-1}\}$ of length $q^m$.
* `Papers.arxiv_2308_04676.theorem_4_2_zccs`: block-concatenated construction of
  $(q^{v+d}, q^d, q^m, q^{m-v})$-ZCCSs.
* `Papers.arxiv_2308_04676.remark_4_3_optimal_zccs`,
  `Papers.arxiv_2308_04676.remark_4_3_v_zero_reduces_to_4_1`: optimality
  $M = N \lfloor L / Z \rfloor$ (`IsOptimalZCCS`) of `zccsCodeSet` and pointwise reduction to
  `cccCodeSet` when $v = 0$ and $b = 1$.

## Source correspondence

* `cc.tex` (`arXiv:2308.04676v1`, Section 4):
  - Theorem 4.2 (`\label{4}`, lines 365–405): `zccsBaseEBF`, `zccsBaseEBF_def`,
    `zccsBaseEBF_apply`, `zccsMemberEBF`, `zccsMemberEBF_def`, `zccsMemberEBF_apply`,
    `zccsCodeSet`, `zccsCodeSet_def`, `zccsCodeSet_apply`, `theorem_4_2_zccs`.
  - Remark 4.3 (lines 408–410): `remark_4_3_optimal_zccs`,
    `remark_4_3_v_zero_reduces_to_4_1`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2308_04676

section Section4ZCCS

/-- Base extended Boolean function $f(x)$ combining $d$ quadratic paths on
$\{0, \dots, m - v - 1\}$ with arbitrary univariate polynomials of degree $< q$ on all $m$
variables:
$$f(x) = \sum_{\alpha=1}^d \sum_{\beta=1}^{m_\alpha - 1}
  a_{\alpha,\beta} x_{\pi_\alpha(\beta)} x_{\pi_\alpha(\beta+1)}
  + \sum_{l=1}^{q-1} \sum_{u=1}^m h_{u,l} x_u^l + h_0.$$ -/
def zccsBaseEBF (q m d v : ℕ)
    (len : Fin d → ℕ) (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (h₀ : ZMod q) :
    ExtendedBooleanFun q m :=
  fun x ↦
    (∑ α : Fin d, ∑ β : Fin (len α - 1),
      a α β * x ⟨(π ⟨α, ⟨β.val, by omega⟩⟩).val, by omega⟩ *
        x ⟨(π ⟨α, ⟨β.val + 1, by omega⟩⟩).val, by omega⟩) +
    (∑ u : Fin m, ∑ l : Fin (q - 1), h u l * x u ^ (l.val + 1)) +
    h₀

/-- Definitional unfolding equation for `zccsBaseEBF`. -/
theorem zccsBaseEBF_def (q m d v : ℕ)
    (len : Fin d → ℕ) (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (h₀ : ZMod q) :
    zccsBaseEBF q m d v len π a h h₀ = fun x ↦
      (∑ α : Fin d, ∑ β : Fin (len α - 1),
        a α β * x ⟨(π ⟨α, ⟨β.val, by omega⟩⟩).val, by omega⟩ *
          x ⟨(π ⟨α, ⟨β.val + 1, by omega⟩⟩).val, by omega⟩) +
      (∑ u : Fin m, ∑ l : Fin (q - 1), h u l * x u ^ (l.val + 1)) +
      h₀ := rfl

/-- Pointwise evaluation equation for `zccsBaseEBF`. -/
@[simp]
theorem zccsBaseEBF_apply (q m d v : ℕ)
    (len : Fin d → ℕ) (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (h₀ : ZMod q) (x : Fin m → ZMod q) :
    zccsBaseEBF q m d v len π a h h₀ x =
      (∑ α : Fin d, ∑ β : Fin (len α - 1),
        a α β * x ⟨(π ⟨α, ⟨β.val, by omega⟩⟩).val, by omega⟩ *
          x ⟨(π ⟨α, ⟨β.val + 1, by omega⟩⟩).val, by omega⟩) +
      (∑ u : Fin m, ∑ l : Fin (q - 1), h u l * x u ^ (l.val + 1)) +
      h₀ := rfl

/-- Sequence-generator extended Boolean function $f^p_n(x)$ obtained from `zccsBaseEBF` by adding
$q$-ary linear terms on path initial vertices, path terminal vertices, and the top $v$ variables:
$$f^p_n(x) = f(x) + \sum_{\alpha=1}^d n_\alpha x_{\pi_\alpha(1)}
  + b \left(\sum_{\alpha=1}^d p_\alpha x_{\pi_\alpha(m_\alpha)}
  + \sum_{k=1}^v p_{k+d} x_{m-v+k}\right).$$ -/
def zccsMemberEBF (q m d v : ℕ) (hvm : v ≤ m)
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (h₀ b : ZMod q)
    (p : Fin (q ^ (v + d))) (n : Fin (q ^ d)) :
    ExtendedBooleanFun q m :=
  fun x ↦
    zccsBaseEBF q m d v len π a h h₀ x +
    (∑ α : Fin d,
      qDigits q d n.val α *
        x ⟨(π ⟨α, ⟨0, hlen α⟩⟩).val, by omega⟩) +
    b * ((∑ α : Fin d,
      qDigits q (v + d) p.val ⟨α.val, by omega⟩ *
        x ⟨(π ⟨α, ⟨len α - 1, by have := hlen α; omega⟩⟩).val, by omega⟩) +
     (∑ k : Fin v,
      qDigits q (v + d) p.val ⟨d + k.val, by omega⟩ *
        x ⟨m - v + k.val, by omega⟩))

/-- Definitional unfolding equation for `zccsMemberEBF`. -/
theorem zccsMemberEBF_def (q m d v : ℕ) (hvm : v ≤ m)
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (h₀ b : ZMod q)
    (p : Fin (q ^ (v + d))) (n : Fin (q ^ d)) :
    zccsMemberEBF q m d v hvm len hlen π a h h₀ b p n = fun x ↦
      zccsBaseEBF q m d v len π a h h₀ x +
      (∑ α : Fin d,
        qDigits q d n.val α *
          x ⟨(π ⟨α, ⟨0, hlen α⟩⟩).val, by omega⟩) +
      b * ((∑ α : Fin d,
        qDigits q (v + d) p.val ⟨α.val, by omega⟩ *
          x ⟨(π ⟨α, ⟨len α - 1, by have := hlen α; omega⟩⟩).val, by omega⟩) +
       (∑ k : Fin v,
        qDigits q (v + d) p.val ⟨d + k.val, by omega⟩ *
          x ⟨m - v + k.val, by omega⟩)) := rfl

/-- Pointwise evaluation equation for `zccsMemberEBF`. -/
@[simp]
theorem zccsMemberEBF_apply (q m d v : ℕ) (hvm : v ≤ m)
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (h₀ b : ZMod q)
    (p : Fin (q ^ (v + d))) (n : Fin (q ^ d)) (x : Fin m → ZMod q) :
    zccsMemberEBF q m d v hvm len hlen π a h h₀ b p n x =
      zccsBaseEBF q m d v len π a h h₀ x +
      (∑ α : Fin d,
        qDigits q d n.val α *
          x ⟨(π ⟨α, ⟨0, hlen α⟩⟩).val, by omega⟩) +
      b * ((∑ α : Fin d,
        qDigits q (v + d) p.val ⟨α.val, by omega⟩ *
          x ⟨(π ⟨α, ⟨len α - 1, by have := hlen α; omega⟩⟩).val, by omega⟩) +
       (∑ k : Fin v,
        qDigits q (v + d) p.val ⟨d + k.val, by omega⟩ *
          x ⟨m - v + k.val, by omega⟩)) := rfl

/-- $Z$-complementary code set collection $\{\mathcal{F}^0, \dots, \mathcal{F}^{q^{v+d}-1}\}$ of
length $q^m$ generated by `zccsMemberEBF`. -/
def zccsCodeSet (q m d v : ℕ) (hvm : v ≤ m)
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (h₀ b : ZMod q) :
    Fin (q ^ (v + d)) → Fin (q ^ d) → Fin (q ^ m) → ZMod q :=
  fun p n ↦
    ebfSeq q m (q ^ m)
      (zccsMemberEBF q m d v hvm len hlen π a h h₀ b p n)

/-- Definitional unfolding equation for `zccsCodeSet`. -/
theorem zccsCodeSet_def (q m d v : ℕ) (hvm : v ≤ m)
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (h₀ b : ZMod q) :
    zccsCodeSet q m d v hvm len hlen π a h h₀ b = fun p n ↦
      ebfSeq q m (q ^ m)
        (zccsMemberEBF q m d v hvm len hlen π a h h₀ b p n) := rfl

/-- Pointwise evaluation equation for `zccsCodeSet`. -/
@[simp]
theorem zccsCodeSet_apply (q m d v : ℕ) (hvm : v ≤ m)
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (h₀ b : ZMod q)
    (p : Fin (q ^ (v + d))) (n : Fin (q ^ d)) (i : Fin (q ^ m)) :
    zccsCodeSet q m d v hvm len hlen π a h h₀ b p n i =
      zccsMemberEBF q m d v hvm len hlen π a h h₀ b p n
        (qDigits q m i.val) :=
  ebfSeq_apply q m (q ^ m) _ i

private lemma sum_fin_split {M : Type*} [AddCommMonoid M] {m v : ℕ} (hvm : v ≤ m)
    (f : Fin m → M) :
    (∑ u : Fin m, f u) =
      (∑ u : Fin (m - v), f ⟨u.val, by omega⟩) +
      (∑ k : Fin v, f ⟨m - v + k.val, by omega⟩) := by
  have h1 : (∑ u : Fin m, f u) = ∑ u : Fin ((m - v) + v), f ⟨u.val, by omega⟩ :=
    Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl
  rw [h1, Fin.sum_univ_add]
  congr 1

/-- For $q \ge 2$, $v \le m$, a partition $\{I_1, \dots, I_d\}$ of $\{0, \dots, m - v - 1\}$ with
bijections $\pi_\alpha \colon \mathrm{Fin}\,m_\alpha \to I_\alpha$ ($m_\alpha \ge 1$), units
$a_{\alpha,\beta}, b \in (\mathbb{Z}/q\mathbb{Z})^\times$, and coefficients
$h_{u,l}, h_0 \in \mathbb{Z}/q\mathbb{Z}$, the sequence-set family `zccsCodeSet` forms a
$(q^{v+d}, q^d, q^m, q^{m-v})$-ZCCS. -/
theorem theorem_4_2_zccs {q m d v : ℕ} [NeZero q] (hq : 2 ≤ q) (hvm : v ≤ m)
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q) (ha : ∀ α β, IsUnit (a α β))
    (h : Fin m → Fin (q - 1) → ZMod q) (h₀ b : ZMod q) (hb : IsUnit b) :
    IsZCCS q (q ^ (v + d)) (q ^ d) (q ^ m) (q ^ (m - v))
      (zccsCodeSet q m d v hvm len hlen π a h h₀ b) := by
  let F := zccsCodeSet q m d v hvm len hlen π a h h₀ b
  let hLo : Fin (m - v) → Fin (q - 1) → ZMod q := fun u l ↦ h ⟨u.val, by omega⟩ l
  let G : Fin (q ^ d) → Fin (q ^ d) → Fin (q ^ (m - v)) → ZMod q := fun p₀ n ↦
    ebfSeq q (m - v) (q ^ (m - v))
      (cccMemberEBFWithScale q (m - v) d len hlen π a hLo h₀ b p₀ n)
  have hG_ccc : IsCCC q (q ^ d) (q ^ (m - v)) G :=
    ccc_aux hq len hlen π a ha hLo h₀ b hb
  rw [isCCC_iff, isMOCS_iff] at hG_ccc
  refine IsZCCS.of_nonneg ?_ ?_
  · intro p p' hpp'
    rw [setCrossCorr_zero]
    have hex_s : ∃ s₀ : Fin (v + d),
        qDigits q (v + d) p.val s₀ ≠
          qDigits q (v + d) p'.val s₀ := by
      by_contra hall
      push Not at hall
      have hp_eq : p = p' := by
        apply Fin.ext
        apply eq_of_qDigit_eq (q := q) (by omega)
        intro k
        by_cases hkd : k < v + d
        · have hk' := hall ⟨k, hkd⟩
          simpa only [qDigits_apply] using hk'
        · have hpow : q ^ (v + d) ≤ q ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          rw [qDigit_eq_zero_of_lt (lt_of_lt_of_le p.isLt hpow),
            qDigit_eq_zero_of_lt (lt_of_lt_of_le p'.isLt hpow)]
      exact hpp' hp_eq
    rcases hex_s with ⟨s₀, hs₀⟩
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    let coord : Fin (v + d) → Fin m := fun s ↦
      if hs : s.val < d then
        ⟨(π ⟨⟨s.val, hs⟩, ⟨len ⟨s.val, hs⟩ - 1,
          by have := hlen ⟨s.val, hs⟩; omega⟩⟩).val, by omega⟩
      else ⟨m - v + (s.val - d), by omega⟩
    have hcoord_inj : Function.Injective coord := by
      intro s₁ s₂ heq
      have hval := congrArg Fin.val heq
      by_cases hs1 : s₁.val < d <;> by_cases hs2 : s₂.val < d
      · dsimp [coord] at hval
        rw [dite_eq_left hs1, dite_eq_left hs2] at hval
        have hinj := π.injective (Fin.ext hval)
        have hfst := (Sigma.ext_iff.mp hinj).1
        exact Fin.ext (Fin.mk.inj hfst)
      · dsimp [coord] at hval
        rw [dite_eq_left hs1, dite_eq_right hs2] at hval
        have hlt := (π ⟨⟨s₁.val, hs1⟩, ⟨len ⟨s₁.val, hs1⟩ - 1,
          by have := hlen ⟨s₁.val, hs1⟩; omega⟩⟩).isLt
        dsimp only at hval
        omega
      · dsimp [coord] at hval
        rw [dite_eq_right hs1, dite_eq_left hs2] at hval
        have hlt := (π ⟨⟨s₂.val, hs2⟩, ⟨len ⟨s₂.val, hs2⟩ - 1,
          by have := hlen ⟨s₂.val, hs2⟩; omega⟩⟩).isLt
        dsimp only at hval
        omega
      · dsimp [coord] at hval
        rw [dite_eq_right hs1, dite_eq_right hs2] at hval
        dsimp only at hval
        exact Fin.ext (by omega)
    let c₀ := coord s₀
    have hdvd_L : q ^ (c₀.val + 1) ∣ q ^ m := Nat.pow_dvd_pow q c₀.isLt
    let g : ExtendedBooleanFun q m := fun x ↦
      b * (∑ s : Fin (v + d), if s = s₀ then 0 else
        qDigits q (v + d) p.val s * x (coord s)) -
      b * (∑ s : Fin (v + d), if s = s₀ then 0 else
        qDigits q (v + d) p'.val s * x (coord s))
    have hg : ∀ x y : Fin m → ZMod q, (∀ s' : Fin m, s' ≠ c₀ → x s' = y s') → g x = g y := by
      intro x y hxy
      dsimp only [g]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        split_ifs with hs
        · rfl
        · exact congrArg _ (hxy (coord s) (fun heq ↦ hs (hcoord_inj heq)))
      · congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        split_ifs with hs
        · rfl
        · exact congrArg _ (hxy (coord s) (fun heq ↦ hs (hcoord_inj heq)))
    let coeff := b * (qDigits q (v + d) p.val s₀ -
      qDigits q (v + d) p'.val s₀)
    have hcoeff : coeff ≠ 0 := by
      dsimp only [coeff]
      exact hb.mul_right_eq_zero.not.mpr (sub_ne_zero.mpr hs₀)
    have hp_sum : ∀ (p₁ : Fin (q ^ (v + d))) (x : Fin m → ZMod q),
        ((∑ α : Fin d,
          qDigits q (v + d) p₁.val ⟨α.val, by omega⟩ *
            x ⟨(π ⟨α, ⟨len α - 1, by have := hlen α; omega⟩⟩).val, by omega⟩) +
         (∑ k : Fin v,
          qDigits q (v + d) p₁.val ⟨d + k.val, by omega⟩ *
            x ⟨m - v + k.val, by omega⟩)) =
        ∑ s : Fin (v + d), qDigits q (v + d) p₁.val s * x (coord s) := by
      intro p₁ x
      symm
      rw [sum_fin_split (m := v + d) (v := v) (by omega)]
      congr 1
      · refine Finset.sum_bij (fun u _ ↦ ⟨u.val, by omega⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun α _ ↦ ⟨⟨α.val, by omega⟩, Finset.mem_univ _, rfl⟩) fun u _ ↦ ?_
        have hs : (⟨u.val, by omega⟩ : Fin (v + d)).val < d := by dsimp; omega
        dsimp [coord]
        rw [dite_eq_left hs]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hidx1 : (⟨(v + d) - v + k.val, by omega⟩ : Fin (v + d)) =
            ⟨d + k.val, by omega⟩ := by
          ext
          dsimp
          omega
        rw [hidx1]
        have hnot : ¬ ((⟨d + k.val, by omega⟩ : Fin (v + d)).val < d) := by
          dsimp
          omega
        have hidx2 : (⟨m - v + ((⟨d + k.val, by omega⟩ : Fin (v + d)).val - d),
            by omega⟩ : Fin m) = ⟨m - v + k.val, by omega⟩ := by
          ext
          dsimp
          omega
        dsimp only [coord]
        rw [dite_eq_right hnot, hidx2]
    have hseq_eq : ∀ i : Fin (q ^ m),
        F p n i - F p' n i =
        ebfSeq q m (q ^ m) (fun x ↦ coeff * x c₀ + g x) i := by
      intro i
      dsimp only [F]
      rw [zccsCodeSet_apply, zccsCodeSet_apply, ebfSeq_apply]
      dsimp only [zccsMemberEBF, coeff, g, c₀]
      rw [hp_sum p, hp_sum p']
      have hsplit1 : (∑ s : Fin (v + d), qDigits q (v + d) p.val s *
          qDigits q m i.val (coord s)) =
          qDigits q (v + d) p.val s₀ *
            qDigits q m i.val (coord s₀) +
          ∑ s : Fin (v + d), if s = s₀ then 0 else
            qDigits q (v + d) p.val s *
              qDigits q m i.val (coord s) := by
        have h1 : (∑ s : Fin (v + d), qDigits q (v + d) p.val s *
            qDigits q m i.val (coord s)) =
            (∑ s : Fin (v + d), if s = s₀ then
              qDigits q (v + d) p.val s *
                qDigits q m i.val (coord s) else 0) +
            (∑ s : Fin (v + d), if s = s₀ then 0 else
              qDigits q (v + d) p.val s *
                qDigits q m i.val (coord s)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          split_ifs <;> simp
        rw [h1]
        simp [Finset.sum_ite_eq']
      have hsplit2 : (∑ s : Fin (v + d), qDigits q (v + d) p'.val s *
          qDigits q m i.val (coord s)) =
          qDigits q (v + d) p'.val s₀ *
            qDigits q m i.val (coord s₀) +
          ∑ s : Fin (v + d), if s = s₀ then 0 else
            qDigits q (v + d) p'.val s *
              qDigits q m i.val (coord s) := by
        have h1 : (∑ s : Fin (v + d), qDigits q (v + d) p'.val s *
            qDigits q m i.val (coord s)) =
            (∑ s : Fin (v + d), if s = s₀ then
              qDigits q (v + d) p'.val s *
                qDigits q m i.val (coord s) else 0) +
            (∑ s : Fin (v + d), if s = s₀ then 0 else
              qDigits q (v + d) p'.val s *
                qDigits q m i.val (coord s)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          split_ifs <;> simp
        rw [h1]
        simp [Finset.sum_ite_eq']
      rw [hsplit1, hsplit2]
      ring
    dsimp only [F] at hseq_eq
    simp_rw [hseq_eq]
    exact sum_phaseChar_ebfSeq_eq_zero (by omega) (le_refl _) c₀ hdvd_L
      coeff hcoeff g hg
  · intro p p' τ hτ0 hτZ
    let K := q ^ v
    let Z := q ^ (m - v)
    have hZ1 : 1 ≤ Z := Nat.one_le_pow (m - v) q (by omega)
    have hKZ : K * Z = q ^ m := by
      dsimp only [K, Z]
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    let pLow : Fin (q ^ (v + d)) → Fin (q ^ d) := fun p₁ ↦
      ⟨p₁.val % q ^ d, Nat.mod_lt p₁.val (pow_pos (by omega) d)⟩
    have hpLow_dig : ∀ (p₁ : Fin (q ^ (v + d))) (α : Fin d),
        qDigits q d (pLow p₁).val α =
          qDigits q (v + d) p₁.val ⟨α.val, by omega⟩ := by
      intro p₁ α
      rw [qDigits_def, qDigits_def]
      dsimp [pLow]
      have hdiv : p₁.val = (p₁.val / q ^ d) * q ^ d + p₁.val % q ^ d := by
        rw [mul_comm]
        exact (Nat.div_add_mod p₁.val (q ^ d)).symm
      conv_rhs => rw [hdiv]
      exact (qDigit_mul_pow_add α.isLt).symm
    let uOff : Fin (q ^ (v + d)) → Fin K → ZMod q := fun p₁ e ↦
      (∑ k : Fin v, ∑ l : Fin (q - 1),
        h ⟨m - v + k.val, by omega⟩ l * (qDigits q v e.val k) ^ (l.val + 1)) +
      b * (∑ k : Fin v,
        qDigits q (v + d) p₁.val ⟨d + k.val, by omega⟩ *
          qDigits q v e.val k)
    have hblock : ∀ (p₁ : Fin (q ^ (v + d))) (n : Fin (q ^ d)) (e : Fin K) (r : Fin Z),
        F p₁ n ⟨e.val * Z + r.val, by
          rw [← hKZ]; have he := e.isLt; have hr := r.isLt; nlinarith⟩ =
        G (pLow p₁) n r + uOff p₁ e := by
      intro p₁ n e r
      dsimp only [F, G]
      rw [zccsCodeSet_apply, ebfSeq_apply,
        cccMemberEBFWithScale_apply, cccBaseEBF_apply]
      dsimp only [zccsMemberEBF, zccsBaseEBF, uOff]
      have hidx_eq : e.val * Z + r.val = r.val + e.val * q ^ (m - v) := by
        dsimp only [Z]
        ring
      have hlo_dig : ∀ s : Fin (m - v),
          qDigits q m (e.val * Z + r.val) ⟨s.val, by omega⟩ =
            qDigits q (m - v) r.val s := by
        intro s
        rw [qDigits_def, qDigits_def, hidx_eq]
        exact qDigit_add_mul_pow s.isLt
      have hhi_dig : ∀ k : Fin v,
          qDigits q m (e.val * Z + r.val) ⟨m - v + k.val, by omega⟩ =
            qDigits q v e.val k := by
        intro k
        rw [qDigits_def, qDigits_def]
        dsimp only
        rw [qDigit_def, qDigit_def, pow_add,
          ← Nat.div_div_eq_div_mul]
        have hqmv_pos : 0 < q ^ (m - v) := pow_pos (by omega) (m - v)
        have hdiv : (e.val * Z + r.val) / q ^ (m - v) = e.val := by
          dsimp only [Z]
          rw [add_comm, Nat.add_mul_div_right _ _ hqmv_pos, Nat.div_eq_of_lt r.isLt, zero_add]
        rw [hdiv]
      have hquad_eq :
          (∑ α : Fin d, ∑ β : Fin (len α - 1),
            a α β *
              qDigits q m (e.val * Z + r.val)
                ⟨(π ⟨α, ⟨β.val, by omega⟩⟩).val, by omega⟩ *
              qDigits q m (e.val * Z + r.val)
                ⟨(π ⟨α, ⟨β.val + 1, by omega⟩⟩).val, by omega⟩) =
          (∑ α : Fin d, ∑ β : Fin (len α - 1),
            a α β *
              qDigits q (m - v) r.val (π ⟨α, ⟨β.val, by omega⟩⟩) *
              qDigits q (m - v) r.val (π ⟨α, ⟨β.val + 1, by omega⟩⟩)) := by
        refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
        rw [hlo_dig (π ⟨α, ⟨β.val, by omega⟩⟩), hlo_dig (π ⟨α, ⟨β.val + 1, by omega⟩⟩)]
      have hpoly_eq :
          (∑ u : Fin m, ∑ l : Fin (q - 1),
            h u l * qDigits q m (e.val * Z + r.val) u ^ (l.val + 1)) =
          (∑ u : Fin (m - v), ∑ l : Fin (q - 1),
            hLo u l * qDigits q (m - v) r.val u ^ (l.val + 1)) +
          (∑ k : Fin v, ∑ l : Fin (q - 1),
            h ⟨m - v + k.val, by omega⟩ l *
              (qDigits q v e.val k) ^ (l.val + 1)) := by
        rw [sum_fin_split (m := m) (v := v) (by omega)]
        congr 1
        · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hlo_dig u]
        · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hhi_dig k]
      have hn_eq :
          (∑ α : Fin d, qDigits q d n.val α *
            qDigits q m (e.val * Z + r.val)
              ⟨(π ⟨α, ⟨0, hlen α⟩⟩).val, by omega⟩) =
          (∑ α : Fin d, qDigits q d n.val α *
            qDigits q (m - v) r.val (π ⟨α, ⟨0, hlen α⟩⟩)) := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [hlo_dig (π ⟨α, ⟨0, hlen α⟩⟩)]
      have hp_lo_eq :
          (∑ α : Fin d, qDigits q (v + d) p₁.val ⟨α.val, by omega⟩ *
            qDigits q m (e.val * Z + r.val)
              ⟨(π ⟨α, ⟨len α - 1, by have := hlen α; omega⟩⟩).val, by omega⟩) =
          (∑ α : Fin d, qDigits q d (pLow p₁).val α *
            qDigits q (m - v) r.val
              (π ⟨α, ⟨len α - 1, by have := hlen α; omega⟩⟩)) := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [hlo_dig, hpLow_dig p₁ α]
      have hp_hi_eq :
          (∑ k : Fin v, qDigits q (v + d) p₁.val ⟨d + k.val, by omega⟩ *
            qDigits q m (e.val * Z + r.val) ⟨m - v + k.val, by omega⟩) =
          (∑ k : Fin v, qDigits q (v + d) p₁.val ⟨d + k.val, by omega⟩ *
            qDigits q v e.val k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hhi_dig k]
      rw [hquad_eq, hpoly_eq, hn_eq, hp_lo_eq, hp_hi_eq]
      ring
    rw [setCrossCorr_def]
    have hsplit_n : ∀ n : Fin (q ^ d),
        aperiodicCrossCorr q (q ^ m) (F p n) (F p' n) τ =
        (∑ e : Fin K, phaseChar q (uOff p e - uOff p' e)) *
          aperiodicCrossCorr q Z (G (pLow p) n) (G (pLow p') n) τ +
        (∑ e ∈ Finset.range (K - 1),
          if he : e + 1 < K then
            phaseChar q (uOff p ⟨e, by omega⟩ - uOff p' ⟨e + 1, he⟩)
          else 0) *
          star (aperiodicCrossCorr q Z (G (pLow p') n) (G (pLow p) n)
            ((Z : ℤ) - τ)) := by
      intro n
      let Fp : Fin (K * Z) → ZMod q := fun i ↦ F p n ⟨i.val, by rw [← hKZ]; exact i.isLt⟩
      let Fp' : Fin (K * Z) → ZMod q := fun i ↦ F p' n ⟨i.val, by rw [← hKZ]; exact i.isLt⟩
      have hcorr_eq : aperiodicCrossCorr q (q ^ m) (F p n) (F p' n) τ =
          aperiodicCrossCorr q (K * Z) Fp Fp' τ := by
        rw [aperiodicCrossCorr_def, aperiodicCrossCorr_def]
        refine Finset.sum_bij
          (fun x _ ↦ (⟨x.1.val, by rw [hKZ]; exact x.1.isLt⟩,
            ⟨x.2.val, by rw [hKZ]; exact x.2.isLt⟩))
          (fun x hx ↦ by
            rw [Finset.mem_filter] at hx ⊢
            exact ⟨Finset.mem_univ _, hx.2⟩)
          (fun _ _ _ _ h ↦ Prod.ext (Fin.ext (congrArg (fun x ↦ x.1.val) h))
            (Fin.ext (congrArg (fun x ↦ x.2.val) h)))
          (fun y hy ↦ by
            rw [Finset.mem_filter] at hy
            exact ⟨(⟨y.1.val, by rw [← hKZ]; exact y.1.isLt⟩,
              ⟨y.2.val, by rw [← hKZ]; exact y.2.isLt⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hcorr_eq]
      exact aperiodicCrossCorr_blockConcat hZ1 Fp Fp'
        (G (pLow p) n) (G (pLow p') n) (uOff p) (uOff p')
        (fun e r ↦ hblock p n e r) (fun e r ↦ hblock p' n e r) hτ0 hτZ
    dsimp only [F] at hsplit_n
    simp_rw [hsplit_n, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_main : (∑ n : Fin (q ^ d),
        aperiodicCrossCorr q Z (G (pLow p) n) (G (pLow p') n) τ) = 0 := by
      rw [← setCrossCorr_def]
      by_cases hp : pLow p = pLow p'
      · rw [hp, ← setAutoCorr_def]
        exact (isGolayComplementarySet_iff.mp (hG_ccc.1 (pLow p'))) τ
          (by omega) (by rw [abs_of_pos hτ0]; omega)
      · exact hG_ccc.2 (pLow p) (pLow p') hp τ (by rw [abs_of_pos hτ0]; omega)
    have hsum_cross : (∑ n : Fin (q ^ d),
        star (aperiodicCrossCorr q Z (G (pLow p') n) (G (pLow p) n)
          ((Z : ℤ) - τ))) = 0 := by
      rw [← star_sum, ← setCrossCorr_def]
      have hzero : setCrossCorr q (q ^ d) Z (G (pLow p')) (G (pLow p))
          ((Z : ℤ) - τ) = 0 := by
        by_cases hp : pLow p' = pLow p
        · rw [hp, ← setAutoCorr_def]
          exact (isGolayComplementarySet_iff.mp (hG_ccc.1 (pLow p)))
            ((Z : ℤ) - τ) (by omega) (by rw [abs_of_pos (by omega)]; omega)
        · exact hG_ccc.2 (pLow p') (pLow p) hp ((Z : ℤ) - τ)
            (by rw [abs_of_pos (by omega)]; omega)
      rw [hzero, star_zero]
    rw [hsum_main, mul_zero, hsum_cross, mul_zero, add_zero]

/-- Since $M / N = q^{v+d} / q^d = q^v = q^m / q^{m-v} = \lfloor L / Z \rfloor$, the
$(q^{v+d}, q^d, q^m, q^{m-v})$-ZCCS `zccsCodeSet` satisfies `IsOptimalZCCS`. -/
theorem remark_4_3_optimal_zccs {q m d v : ℕ} [NeZero q] (hq : 2 ≤ q) (hvm : v ≤ m)
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q) (ha : ∀ α β, IsUnit (a α β))
    (h : Fin m → Fin (q - 1) → ZMod q) (h₀ b : ZMod q) (hb : IsUnit b) :
    IsOptimalZCCS q (q ^ (v + d)) (q ^ d) (q ^ m) (q ^ (m - v))
      (zccsCodeSet q m d v hvm len hlen π a h h₀ b) := by
  refine ⟨theorem_4_2_zccs hq hvm len hlen π a ha h h₀ b hb, ?_⟩
  have hpow_m : q ^ m = q ^ v * q ^ (m - v) := by
    rw [← pow_add, Nat.add_sub_cancel' hvm]
  have hdiv : q ^ m / q ^ (m - v) = q ^ v := by
    rw [hpow_m]
    exact Nat.mul_div_left (q ^ v) (pow_pos (by omega) (m - v))
  rw [hdiv, mul_comm, pow_add]

/-- When $v = 0$ and $b = 1$, `zccsCodeSet` reduces pointwise to `cccCodeSet`. -/
theorem remark_4_3_v_zero_reduces_to_4_1 {q m d : ℕ}
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin m)
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (h₀ : ZMod q)
    (p : Fin (q ^ (0 + d))) (n : Fin (q ^ d)) (i : Fin (q ^ m)) :
    zccsCodeSet q m d 0 (Nat.zero_le m) len hlen π a h h₀ 1 p n i =
      cccCodeSet q m d len hlen π a h h₀
        ⟨p.val, Nat.lt_of_lt_of_eq p.isLt (by rw [zero_add])⟩ n i := by
  rw [zccsCodeSet_apply, cccCodeSet_apply, zccsMemberEBF_apply, zccsBaseEBF_apply,
    cccMemberEBF_apply, cccMemberEBFWithScale_apply, cccBaseEBF_apply]
  simp

end Section4ZCCS

end Papers.arxiv_2308_04676
