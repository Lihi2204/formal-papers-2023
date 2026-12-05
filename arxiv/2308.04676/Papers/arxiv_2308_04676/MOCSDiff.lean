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

public import Papers.arxiv_2308_04676.Preliminaries

/-!
# Extended Boolean Difference and Shift Helpers for Section 3 MOCSs (`arXiv:2308.04676v1`)

This module defines the flexible-length Mutually Orthogonal Complementary Set (MOCS) generator
family from Section 3 of Hongyang Xiao and Xiwang Cao, *"New Constructions of Mutually
Orthogonal Complementary Sets and Z-Complementary Code Sets Based on Extended Boolean Functions"*
(`arXiv:2308.04676v1`), together with its length bounds, quadratic difference identity, and
first-difference digit-shift invariance lemmas.

## Main declarations

* `Papers.arxiv_2308_04676.mocsBaseEBF`, `Papers.arxiv_2308_04676.mocsMemberEBF`,
  `Papers.arxiv_2308_04676.mocsLength`, `Papers.arxiv_2308_04676.mocsCodeSet`: extended
  Boolean function family $\mathcal{F}^p$ ($0 \le p < q^{d'}$) of set size $q^{v+d}$ and flexible
  length $L = a_m q^{m-1} + \sum_{k=1}^{v-1} a_k q^{m - v + k - 1} + q^u$.
* `Papers.arxiv_2308_04676.pow_lt_mocsLength`,
  `Papers.arxiv_2308_04676.mocsLength_lt_pow`: two-sided bounds $q^{m-1} < L < q^m$.
* `Papers.arxiv_2308_04676.mocs_case2_diff`,
  `Papers.arxiv_2308_04676.mocs_case2_shift_lt`: single-digit shift phase-difference formula
  and truncation-range invariance.
* `Papers.arxiv_2308_04676.mocsFirstDiff`,
  `Papers.arxiv_2308_04676.mocs_firstDiff_shift_invariant`: minimal differing coordinate
  $(\alpha_1, \beta_1)$ and its invariance under shifting $\pi_{\alpha_1}(\beta_1 - 1)$.

## Source correspondence

* `cc.tex` (`arXiv:2308.04676v1`, Section 3):
  - Theorem 3.6 (`\label{thm1}`, lines 218–305): `mocsBaseEBF`, `mocsBaseEBF_def`,
    `mocsBaseEBF_apply`, `mocsMemberEBF`, `mocsMemberEBF_def`, `mocsMemberEBF_apply`,
    `mocsLength`, `mocsLength_def`, `pow_lt_mocsLength`, `mocsLength_lt_pow`, `mocsCodeSet`,
    `mocsCodeSet_def`, `mocsCodeSet_apply`, `mocs_case2_diff`, `mocs_case2_shift_lt`,
    `mocsFirstDiff`, `mocs_firstDiff_shift_invariant`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2308_04676

section Section3MOCSDiff

/-- Embeds a low coordinate index `s : Fin (m - v)` into `Fin m`. -/
def loCoord {m v : ℕ} (s : Fin (m - v)) : Fin m := ⟨s.val, by omega⟩

@[simp]
lemma loCoord_val {m v : ℕ} (s : Fin (m - v)) : (loCoord (m := m) s).val = s.val := rfl

/-- Embeds a high coordinate index `k : Fin v` into `Fin m` as `m - v + k`. -/
def hiCoord {m v : ℕ} (hvm : v ≤ m) (k : Fin v) : Fin m := ⟨m - v + k.val, by omega⟩

@[simp]
lemma hiCoord_val {m v : ℕ} (hvm : v ≤ m) (k : Fin v) :
    (hiCoord hvm k).val = m - v + k.val := rfl

/-- Low and high coordinate embeddings into `Fin m` have disjoint images. -/
lemma loCoord_ne_hiCoord {m v : ℕ} (hvm : v ≤ m) (s : Fin (m - v)) (k : Fin v) :
    loCoord s ≠ hiCoord hvm k := by
  intro h
  have hv := congrArg Fin.val h
  have hs := s.isLt
  dsimp [loCoord, hiCoord] at hv
  omega

/-- The low coordinate embedding `loCoord` is injective. -/
lemma loCoord_inj {m v : ℕ} {s₁ s₂ : Fin (m - v)}
    (h : loCoord (m := m) s₁ = loCoord (m := m) s₂) : s₁ = s₂ := by
  have hv := congrArg Fin.val h
  dsimp [loCoord] at hv
  exact Fin.ext hv

/-- Previous path coordinate $\pi_{\alpha_1}(\beta_1 - 1)$ in `Fin m` associated to `p = ⟨α₁, β₁⟩`
with `0 < β₁.val`. -/
def mocsPrevCoord {m d v : ℕ} (len : Fin d → ℕ) (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (p : Σ α : Fin d, Fin (len α)) (hp : 0 < p.2.val) : Fin m :=
  loCoord (π ⟨p.1, ⟨p.2.val - 1, lt_trans (Nat.sub_lt hp Nat.zero_lt_one) p.2.isLt⟩⟩)

/-- Congruence for `mocsPrevCoord` across equal sigma pairs. -/
lemma mocsPrevCoord_congr {m d v : ℕ} {len : Fin d → ℕ}
    {π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v)}
    {p₁ p₂ : Σ α : Fin d, Fin (len α)} {hp₁ : 0 < p₁.2.val} {hp₂ : 0 < p₂.2.val} (h : p₁ = p₂) :
    mocsPrevCoord (m := m) len π p₁ hp₁ = mocsPrevCoord (m := m) len π p₂ hp₂ := by
  subst h; rfl

/-- Base extended Boolean function $f(x)$ combining $d$ quadratic paths on
$\{0, \dots, m - v - 1\}$, cross terms with the top $v$ variables, and univariate polynomials:
$$f(x) = \sum_{\alpha=1}^d \sum_{\beta=1}^{m_\alpha - 1}
  a_{\alpha,\beta} x_{\pi_\alpha(\beta)} x_{\pi_\alpha(\beta+1)}
  + \sum_{\alpha=1}^d \sum_{\beta=1}^{m_\alpha} \sum_{k=1}^v
  b_{\alpha,\beta,k} x_{\pi_\alpha(\beta)} x_{m-v+k}
  + \sum_{l=1}^{q-1} \sum_{s=1}^m c_{s,l} x_s^l + c_0.$$ -/
def mocsBaseEBF (q m d v : ℕ) (hvm : v < m)
    (len : Fin d → ℕ) (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (b : (α : Fin d) → Fin (len α) → Fin v → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (c₀ : ZMod q) :
    ExtendedBooleanFun q m :=
  fun x ↦
    (∑ α : Fin d, ∑ β : Fin (len α - 1),
      a α β * x (loCoord (π ⟨α, ⟨β.val, by omega⟩⟩)) *
        x (loCoord (π ⟨α, ⟨β.val + 1, by omega⟩⟩))) +
    (∑ α : Fin d, ∑ β : Fin (len α), ∑ k : Fin v,
      b α β k * x (loCoord (π ⟨α, β⟩)) * x (hiCoord (by omega) k)) +
    (∑ s : Fin m, ∑ l : Fin (q - 1), h s l * x s ^ (l.val + 1)) + c₀

/-- Unapplied definitional equation for `mocsBaseEBF`. -/
theorem mocsBaseEBF_def (q m d v : ℕ) (hvm : v < m)
    (len : Fin d → ℕ) (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (b : (α : Fin d) → Fin (len α) → Fin v → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (c₀ : ZMod q) :
    mocsBaseEBF q m d v hvm len π a b h c₀ =
      fun x ↦
        (∑ α : Fin d, ∑ β : Fin (len α - 1),
          a α β * x (loCoord (π ⟨α, ⟨β.val, by omega⟩⟩)) *
            x (loCoord (π ⟨α, ⟨β.val + 1, by omega⟩⟩))) +
        (∑ α : Fin d, ∑ β : Fin (len α), ∑ k : Fin v,
          b α β k * x (loCoord (π ⟨α, β⟩)) * x (hiCoord (by omega) k)) +
        (∑ s : Fin m, ∑ l : Fin (q - 1), h s l * x s ^ (l.val + 1)) + c₀ := rfl

/-- Pointwise evaluation formula for `mocsBaseEBF`. -/
@[simp]
theorem mocsBaseEBF_apply (q m d v : ℕ) (hvm : v < m)
    (len : Fin d → ℕ) (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (b : (α : Fin d) → Fin (len α) → Fin v → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (c₀ : ZMod q) (x : Fin m → ZMod q) :
    mocsBaseEBF q m d v hvm len π a b h c₀ x =
      (∑ α : Fin d, ∑ β : Fin (len α - 1),
        a α β * x (loCoord (π ⟨α, ⟨β.val, by omega⟩⟩)) *
          x (loCoord (π ⟨α, ⟨β.val + 1, by omega⟩⟩))) +
      (∑ α : Fin d, ∑ β : Fin (len α), ∑ k : Fin v,
        b α β k * x (loCoord (π ⟨α, β⟩)) * x (hiCoord (by omega) k)) +
      (∑ s : Fin m, ∑ l : Fin (q - 1), h s l * x s ^ (l.val + 1)) + c₀ := rfl

/-- Sequence-generator extended Boolean function $f^p_n(x)$ obtained from `mocsBaseEBF` by adding
$q$-ary linear terms on path initial vertices, top variables, and the first $d'$ path terminal
vertices:
$$f^p_n(x) = f(x) + \sum_{\alpha=1}^d n_\alpha x_{\pi_\alpha(1)}
  + \sum_{k=1}^v n_{k+d} x_{m-v+k}
  + c \sum_{\alpha=1}^{d'} p_\alpha x_{\pi_\alpha(m_\alpha)}.$$ -/
def mocsMemberEBF (q m d d' v : ℕ) (hd'd : d' < d) (hvm : v < m)
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q)
    (b : (α : Fin d) → Fin (len α) → Fin v → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (c₀ c : ZMod q)
    (p : Fin (q ^ d')) (n : Fin (q ^ (v + d))) :
    ExtendedBooleanFun q m :=
  fun x ↦
    mocsBaseEBF q m d v hvm len π a b h c₀ x +
    (∑ α : Fin d,
      qDigits q (v + d) n.val ⟨α.val, by omega⟩ *
        x (loCoord (π ⟨α, ⟨0, hlen α⟩⟩))) +
    (∑ k : Fin v,
      qDigits q (v + d) n.val ⟨d + k.val, by omega⟩ *
        x (hiCoord (by omega) k)) +
    c * (∑ α : Fin d',
      qDigits q d' p.val α *
        x (loCoord (π ⟨⟨α.val, Nat.lt_trans α.isLt hd'd⟩,
          ⟨len ⟨α.val, Nat.lt_trans α.isLt hd'd⟩ - 1,
            by have := hlen ⟨α.val, Nat.lt_trans α.isLt hd'd⟩; omega⟩⟩)))

/-- Unapplied definitional equation for `mocsMemberEBF`. -/
theorem mocsMemberEBF_def (q m d d' v : ℕ) (hd'd : d' < d) (hvm : v < m)
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q) (b : (α : Fin d) → Fin (len α) → Fin v → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (c₀ c : ZMod q)
    (p : Fin (q ^ d')) (n : Fin (q ^ (v + d))) :
    mocsMemberEBF q m d d' v hd'd hvm len hlen π a b h c₀ c p n =
      fun x ↦
        mocsBaseEBF q m d v hvm len π a b h c₀ x +
        (∑ α : Fin d, qDigits q (v + d) n.val ⟨α.val, by omega⟩ *
          x (loCoord (π ⟨α, ⟨0, hlen α⟩⟩))) +
        (∑ k : Fin v, qDigits q (v + d) n.val ⟨d + k.val, by omega⟩ *
          x (hiCoord (by omega) k)) +
        c * (∑ α : Fin d', qDigits q d' p.val α *
          x (loCoord (π ⟨⟨α.val, Nat.lt_trans α.isLt hd'd⟩,
            ⟨len ⟨α.val, Nat.lt_trans α.isLt hd'd⟩ - 1,
              by have := hlen ⟨α.val, Nat.lt_trans α.isLt hd'd⟩; omega⟩⟩))) := rfl

/-- Pointwise evaluation formula for `mocsMemberEBF`. -/
@[simp]
theorem mocsMemberEBF_apply (q m d d' v : ℕ) (hd'd : d' < d) (hvm : v < m)
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q) (b : (α : Fin d) → Fin (len α) → Fin v → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (c₀ c : ZMod q)
    (p : Fin (q ^ d')) (n : Fin (q ^ (v + d))) (x : Fin m → ZMod q) :
    mocsMemberEBF q m d d' v hd'd hvm len hlen π a b h c₀ c p n x =
      mocsBaseEBF q m d v hvm len π a b h c₀ x +
      (∑ α : Fin d, qDigits q (v + d) n.val ⟨α.val, by omega⟩ *
        x (loCoord (π ⟨α, ⟨0, hlen α⟩⟩))) +
      (∑ k : Fin v, qDigits q (v + d) n.val ⟨d + k.val, by omega⟩ *
        x (hiCoord (by omega) k)) +
      c * (∑ α : Fin d', qDigits q d' p.val α *
        x (loCoord (π ⟨⟨α.val, Nat.lt_trans α.isLt hd'd⟩,
          ⟨len ⟨α.val, Nat.lt_trans α.isLt hd'd⟩ - 1,
            by have := hlen ⟨α.val, Nat.lt_trans α.isLt hd'd⟩; omega⟩⟩))) := rfl

/-- Flexible truncation length
$L = a_m q^{m-1} + \sum_{k=1}^{v-1} a_k q^{m - v + k - 1} + q^u$. -/
def mocsLength (q m v u topDigit : ℕ) (midDigits : Fin (v - 1) → ℕ) : ℕ :=
  topDigit * q ^ (m - 1) + (∑ k : Fin (v - 1), midDigits k * q ^ (m - v + k.val)) + q ^ u

/-- Definitional unfolding equation for `mocsLength`. -/
theorem mocsLength_def (q m v u topDigit : ℕ) (midDigits : Fin (v - 1) → ℕ) :
    mocsLength q m v u topDigit midDigits =
      topDigit * q ^ (m - 1) + (∑ k : Fin (v - 1), midDigits k * q ^ (m - v + k.val)) + q ^ u :=
  rfl

/-- Strict lower bound `q ^ (m - 1) < mocsLength q m v u topDigit midDigits` whenever `0 < q` and
`0 < topDigit`. -/
theorem pow_lt_mocsLength {q m v u topDigit : ℕ} (hq : 0 < q) (htop_pos : 0 < topDigit)
    (midDigits : Fin (v - 1) → ℕ) :
    q ^ (m - 1) < mocsLength q m v u topDigit midDigits := by
  rw [mocsLength_def]
  have h1 : 1 * q ^ (m - 1) ≤ topDigit * q ^ (m - 1) := Nat.mul_le_mul_right _ htop_pos
  have h2 : 0 < q ^ u := pow_pos hq u
  omega

/-- Mutually orthogonal complementary set family $\{\mathcal{F}^0, \dots, \mathcal{F}^{q^{d'}-1}\}$
generated by truncating `mocsMemberEBF` to `mocsLength`. -/
def mocsCodeSet (q m d d' v u topDigit : ℕ) (midDigits : Fin (v - 1) → ℕ)
    (hd'd : d' < d) (hvm : v < m)
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q) (b : (α : Fin d) → Fin (len α) → Fin v → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (c₀ c : ZMod q) :
    Fin (q ^ d') → Fin (q ^ (v + d)) →
      Fin (mocsLength q m v u topDigit midDigits) → ZMod q :=
  fun p n ↦
    ebfSeq q m (mocsLength q m v u topDigit midDigits)
      (mocsMemberEBF q m d d' v hd'd hvm len hlen π a b h c₀ c p n)

/-- Unapplied definitional equation for `mocsCodeSet`. -/
theorem mocsCodeSet_def (q m d d' v u topDigit : ℕ) (midDigits : Fin (v - 1) → ℕ)
    (hd'd : d' < d) (hvm : v < m)
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q) (b : (α : Fin d) → Fin (len α) → Fin v → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (c₀ c : ZMod q) :
    mocsCodeSet q m d d' v u topDigit midDigits hd'd hvm len hlen π a b h c₀ c =
      fun p n ↦
        ebfSeq q m (mocsLength q m v u topDigit midDigits)
          (mocsMemberEBF q m d d' v hd'd hvm len hlen π a b h c₀ c p n) := rfl

/-- Pointwise evaluation formula for `mocsCodeSet`. -/
@[simp]
theorem mocsCodeSet_apply (q m d d' v u topDigit : ℕ) (midDigits : Fin (v - 1) → ℕ)
    (hd'd : d' < d) (hvm : v < m)
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q) (b : (α : Fin d) → Fin (len α) → Fin v → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (c₀ c : ZMod q)
    (p : Fin (q ^ d')) (n : Fin (q ^ (v + d)))
    (i : Fin (mocsLength q m v u topDigit midDigits)) :
    mocsCodeSet q m d d' v u topDigit midDigits hd'd hvm len hlen π a b h c₀ c p n i =
      ebfSeq q m (mocsLength q m v u topDigit midDigits)
        (mocsMemberEBF q m d d' v hd'd hvm len hlen π a b h c₀ c p n) i := rfl

/-- Prefix sum bound `u < m - v` when `u = ∑_{α < d'} m_α + u'` with `d' < d` and `u' < m_{d'}`. -/
lemma mocs_u_lt_mv {m d d' v u u' : ℕ} (hd'd : d' < d)
    (len : Fin d → ℕ) (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (hu'lt : u' < len ⟨d', hd'd⟩)
    (hu_eq : u = (∑ α : Fin d, if α.val < d' then len α else 0) + u') :
    u < m - v := by
  have hcard : ∑ α : Fin d, len α = m - v := by
    simpa [Fintype.card_sigma] using Fintype.card_congr π
  have hle : (∑ α : Fin d, if α.val < d' then len α else 0) + len ⟨d', hd'd⟩ ≤
      ∑ α : Fin d, len α := by
    have hsplit : (∑ α : Fin d, if α.val ≤ d' then len α else 0) =
        (∑ α : Fin d, if α.val < d' then len α else 0) + len ⟨d', hd'd⟩ := by
      have hterm : ∀ α : Fin d,
          (if α.val ≤ d' then len α else 0) = (if α.val < d' then len α else 0) +
            (if α = ⟨d', hd'd⟩ then len ⟨d', hd'd⟩ else 0) := by
        intro α
        by_cases hlt : α.val < d'
        · have hne : α ≠ ⟨d', hd'd⟩ := fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt
          rw [ite_eq_left (by omega), ite_eq_left hlt, ite_eq_right hne, add_zero]
        · by_cases heq : α = ⟨d', hd'd⟩
          · subst heq; rw [ite_eq_left (le_refl _), ite_eq_right hlt, ite_eq_left rfl, zero_add]
          · have hnot : ¬ (α.val ≤ d') := fun hle' ↦ heq (Fin.ext (by dsimp; omega))
            rw [ite_eq_right hnot, ite_eq_right hlt, ite_eq_right heq, add_zero]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq']
    rw [← hsplit]
    refine Finset.sum_le_sum fun α _ ↦ ?_
    split_ifs <;> omega
  omega

private lemma mocs_base_decomp {q m v topDigit : ℕ} (hq : 2 ≤ q) (hv1 : 1 ≤ v) (hvm : v < m)
    (htop_lt : topDigit < q) (midDigits : Fin (v - 1) → ℕ)
    (hmid_lt : ∀ k : Fin (v - 1), midDigits k < q) :
    let B := topDigit * q ^ (m - 1) + ∑ k : Fin (v - 1), midDigits k * q ^ (m - v + k.val)
    ∃ Q_B : ℕ, B = Q_B * q ^ (m - v) ∧ Q_B + 1 ≤ q ^ v := by
  intro B
  let Q_B := topDigit * q ^ (v - 1) + ∑ k : Fin (v - 1), midDigits k * q ^ k.val
  refine ⟨Q_B, ?_, ?_⟩
  · dsimp only [B, Q_B]
    rw [add_mul, Finset.sum_mul, mul_assoc, ← pow_add, show v - 1 + (m - v) = m - 1 by omega]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, ← pow_add]
    congr 2; omega
  · have h1 : topDigit * q ^ (v - 1) ≤ (q - 1) * q ^ (v - 1) :=
      Nat.mul_le_mul_right _ (Nat.le_pred_of_lt htop_lt)
    have h2 : (∑ k : Fin (v - 1), midDigits k * q ^ k.val) ≤
        ∑ k : Fin (v - 1), (q - 1) * q ^ k.val :=
      Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (hmid_lt k))
    have hgeom : (∑ k : Fin (v - 1), (q - 1) * q ^ k.val) + 1 = q ^ (v - 1) := by
      have hsub : (∑ k : Fin (v - 1), (q - 1) * q ^ k.val) =
          ∑ s ∈ Finset.range (v - 1), (q - 1) * q ^ s :=
        Finset.sum_bij (fun k _ ↦ k.val) (fun k _ ↦ Finset.mem_range.mpr k.isLt)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun s hs ↦ ⟨⟨s, Finset.mem_range.mp hs⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      rw [hsub]
      clear h1 h2 hsub Q_B B
      induction (v - 1) with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, pow_succ]
        have hmul : (q - 1) * q ^ K + q ^ K = q ^ K * q := by
          calc
            (q - 1) * q ^ K + q ^ K = (q - 1 + 1) * q ^ K := by rw [add_mul, one_mul]
            _ = q ^ K * q := by rw [Nat.sub_add_cancel (by omega), mul_comm]
        omega
    have hqv : q ^ v = (q - 1) * q ^ (v - 1) + q ^ (v - 1) := by
      conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ']
      calc
        q * q ^ (v - 1) = (q - 1 + 1) * q ^ (v - 1) := by rw [Nat.sub_add_cancel (by omega)]
        _ = (q - 1) * q ^ (v - 1) + q ^ (v - 1) := by rw [add_mul, one_mul]
    omega

/-- Strict upper bound `mocsLength q m v u topDigit midDigits < q ^ m` under the partition
and prefix-length bounds with base-$q$ digits $< q$. -/
theorem mocsLength_lt_pow {q m d d' v u u' topDigit : ℕ} (hq : 2 ≤ q)
    (hd'd : d' < d) (hv1 : 1 ≤ v) (hvm : v < m)
    (len : Fin d → ℕ) (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (hu'lt : u' < len ⟨d', hd'd⟩)
    (hu_eq : u = (∑ α : Fin d, if α.val < d' then len α else 0) + u')
    (htop_lt : topDigit < q) (midDigits : Fin (v - 1) → ℕ)
    (hmid_lt : ∀ k : Fin (v - 1), midDigits k < q) :
    mocsLength q m v u topDigit midDigits < q ^ m := by
  have humv : u < m - v := mocs_u_lt_mv hd'd len π hu'lt hu_eq
  obtain ⟨Q_B, hB, hQB⟩ := mocs_base_decomp hq hv1 hvm htop_lt midDigits hmid_lt
  have hqu_lt : q ^ u < q ^ (m - v) := by
    have h1 : q ^ (u + 1) ≤ q ^ (m - v) := Nat.pow_le_pow_right (by omega) humv
    have h2 : q ^ u * 2 ≤ q ^ u * q := Nat.mul_le_mul_left (q ^ u) hq
    have hpos : 0 < q ^ u := pow_pos (by omega) u
    rw [pow_succ] at h1; omega
  have hBm : Q_B * q ^ (m - v) + q ^ (m - v) ≤ q ^ m := by
    have hmul : (Q_B + 1) * q ^ (m - v) ≤ q ^ v * q ^ (m - v) := Nat.mul_le_mul_right _ hQB
    rwa [add_mul, one_mul, ← pow_add, Nat.add_sub_cancel' (by omega)] at hmul
  rw [mocsLength_def, hB]
  omega

/-- Phase-exponent difference formula for `mocsMemberEBF` under simultaneous modular digit shifts
by `t` at the predecessor coordinate $\pi_{\alpha_1}(\beta_1 - 1)$. -/
lemma mocs_case2_diff {q m d d' v : ℕ} (hq : 2 ≤ q)
    (hd'd : d' < d) (hvm : v < m)
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q) (b : (α : Fin d) → Fin (len α) → Fin v → ZMod q)
    (h : Fin m → Fin (q - 1) → ZMod q) (c₀ c : ZMod q)
    (p p' : Fin (q ^ d')) (n : Fin (q ^ (v + d))) (i j : ℕ)
    (hagree_hi : ∀ k : Fin v,
      qDigit q i (m - v + k.val) =
        qDigit q j (m - v + k.val))
    (α₁ : Fin d) (β₁ : Fin (len α₁)) (hβ₁_pos : 0 < β₁.val)
    (hβ₁_min : ∀ β : Fin (len α₁), β < β₁ →
      qDigit q i (π ⟨α₁, β⟩).val =
        qDigit q j (π ⟨α₁, β⟩).val)
    (t : ZMod q) :
    let s_star := mocsPrevCoord (m := m) len π ⟨α₁, β₁⟩ hβ₁_pos
    let i' := qShiftDigit q m i s_star t
    let j' := qShiftDigit q m j s_star t
    (mocsMemberEBF q m d d' v hd'd hvm len hlen π a b h c₀ c p n
      (qDigits q m i') -
     mocsMemberEBF q m d d' v hd'd hvm len hlen π a b h c₀ c p' n
      (qDigits q m j')) =
    (mocsMemberEBF q m d d' v hd'd hvm len hlen π a b h c₀ c p n
      (qDigits q m i) -
     mocsMemberEBF q m d d' v hd'd hvm len hlen π a b h c₀ c p' n
      (qDigits q m j)) +
      t * (a α₁ ⟨β₁.val - 1, by have := β₁.isLt; omega⟩ *
        (qDigit q i (π ⟨α₁, β₁⟩).val -
         qDigit q j (π ⟨α₁, β₁⟩).val)) := by
  intro s_star i' j'
  set xi : Fin m → ZMod q := qDigits q m i
  set xj : Fin m → ZMod q := qDigits q m j
  set xi' : Fin m → ZMod q := qDigits q m i'
  set xj' : Fin m → ZMod q := qDigits q m j'
  have hxi'_self : xi' s_star = xi s_star + t := by
    simp only [xi', xi, i', qDigits_def]
    exact qDigit_qShiftDigit_self (by omega) s_star t
  have hxj'_self : xj' s_star = xj s_star + t := by
    simp only [xj', xj, j', qDigits_def]
    exact qDigit_qShiftDigit_self (by omega) s_star t
  have hxi'_ne : ∀ s : Fin m, s ≠ s_star → xi' s = xi s := fun s hs ↦ by
    simp only [xi', xi, i', qDigits_def]
    exact qDigit_qShiftDigit_ne (by omega) hs t
  have hxj'_ne : ∀ s : Fin m, s ≠ s_star → xj' s = xj s := fun s hs ↦ by
    simp only [xj', xj, j', qDigits_def]
    exact qDigit_qShiftDigit_ne (by omega) hs t
  have hxi_eq : ∀ s : Fin m, xi s = qDigit q i s.val := fun _ ↦
    qDigits_apply q m i _
  have hxj_eq : ∀ s : Fin m, xj s = qDigit q j s.val := fun _ ↦
    qDigits_apply q m j _
  have hagree_star : xi s_star = xj s_star := by
    rw [hxi_eq, hxj_eq]
    exact hβ₁_min ⟨β₁.val - 1, by have := β₁.isLt; omega⟩ (Fin.mk_lt_mk.mpr (by omega))
  have hagree'_star : xi' s_star = xj' s_star := by rw [hxi'_self, hxj'_self, hagree_star]
  let qPair (x : Fin m → ZMod q) (α : Fin d) (β : Fin (len α - 1)) : ZMod q :=
    a α β * x (loCoord (π ⟨α, ⟨β.val, by omega⟩⟩)) * x (loCoord (π ⟨α, ⟨β.val + 1, by omega⟩⟩))
  let quadT (x : Fin m → ZMod q) : ZMod q := ∑ α : Fin d, ∑ β : Fin (len α - 1), qPair x α β
  let crossT (x : Fin m → ZMod q) : ZMod q := ∑ α : Fin d, ∑ β : Fin (len α), ∑ k : Fin v,
    b α β k * x (loCoord (π ⟨α, β⟩)) * x (hiCoord (by omega) k)
  let polyT (x : Fin m → ZMod q) : ZMod q :=
    ∑ s : Fin m, ∑ l : Fin (q - 1), h s l * x s ^ (l.val + 1)
  let n1T (x : Fin m → ZMod q) : ZMod q := ∑ α : Fin d,
    qDigits q (v + d) n.val ⟨α.val, by omega⟩ * x (loCoord (π ⟨α, ⟨0, hlen α⟩⟩))
  let n2T (x : Fin m → ZMod q) : ZMod q := ∑ k : Fin v,
    qDigits q (v + d) n.val ⟨d + k.val, by omega⟩ * x (hiCoord (by omega) k)
  let pT (p₀ : Fin (q ^ d')) (x : Fin m → ZMod q) : ZMod q := ∑ α : Fin d',
    qDigits q d' p₀.val α *
      x (loCoord (π ⟨⟨α.val, Nat.lt_trans α.isLt hd'd⟩,
        ⟨len ⟨α.val, Nat.lt_trans α.isLt hd'd⟩ - 1,
          by have := hlen ⟨α.val, Nat.lt_trans α.isLt hd'd⟩; omega⟩⟩))
  have hpoly_eq : polyT xi' - polyT xj' = polyT xi - polyT xj := by
    dsimp only [polyT]; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hss : s = s_star
    · subst hss; rw [hagree_star, hagree'_star, sub_self, sub_self]
    · rw [hxi'_ne s hss, hxj'_ne s hss]
  have hcross_eq : crossT xi' - crossT xj' = crossT xi - crossT xj := by
    dsimp only [crossT]; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hne : hiCoord (by omega) k ≠ s_star := (loCoord_ne_hiCoord (by omega) _ k).symm
    rw [hxi'_ne _ hne, hxj'_ne _ hne]
    have hhi : xi (hiCoord (by omega) k) = xj (hiCoord (by omega) k) := by
      rw [hxi_eq, hxj_eq]
      exact hagree_hi k
    by_cases hlo : loCoord (π ⟨α, β⟩) = s_star
    · rw [hlo, hagree_star, hagree'_star, hhi, sub_self, sub_self]
    · rw [hxi'_ne _ hlo, hxj'_ne _ hlo]
  have hn1_eq : n1T xi' - n1T xj' = n1T xi - n1T xj := by
    dsimp only [n1T]; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hlo : loCoord (π ⟨α, ⟨0, hlen α⟩⟩) = s_star
    · rw [hlo, hagree_star, hagree'_star, sub_self, sub_self]
    · rw [hxi'_ne _ hlo, hxj'_ne _ hlo]
  have hn2_eq : n2T xi' - n2T xj' = n2T xi - n2T xj := by
    dsimp only [n2T]; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hne : hiCoord (by omega) k ≠ s_star := (loCoord_ne_hiCoord (by omega) _ k).symm
    rw [hxi'_ne _ hne, hxj'_ne _ hne]
  have hp_eq : pT p xi' - pT p' xj' = pT p xi - pT p' xj := by
    dsimp only [pT]; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hne : loCoord (π ⟨⟨α.val, by omega⟩, ⟨len ⟨α.val, by omega⟩ - 1,
        by have := hlen ⟨α.val, by omega⟩; omega⟩⟩) ≠ s_star := by
      intro heq
      have hinj := π.injective (loCoord_inj heq)
      have hlen_eq : len ⟨α.val, by omega⟩ = len α₁ := congrArg len (Sigma.ext_iff.mp hinj).1
      have hsnd : len ⟨α.val, by omega⟩ - 1 = β₁.val - 1 :=
        congrArg (fun x : Σ γ : Fin d, Fin (len γ) ↦ x.2.val) hinj
      have hβ₁_lt : β₁.val < len α₁ := β₁.isLt
      omega
    rw [hxi'_ne _ hne, hxj'_ne _ hne]
  have hquad_eq : quadT xi' - quadT xj' = (quadT xi - quadT xj) +
      t * (a α₁ ⟨β₁.val - 1, by have := β₁.isLt; omega⟩ *
        (xi (loCoord (π ⟨α₁, β₁⟩)) - xj (loCoord (π ⟨α₁, β₁⟩)))) := by
    dsimp only [quadT]
    have hβ₁_lt : β₁.val < len α₁ := β₁.isLt
    let β₀ : Fin (len α₁ - 1) := ⟨β₁.val - 1, by omega⟩
    have hβ₀_succ : (⟨β₀.val + 1, by omega⟩ : Fin (len α₁)) = β₁ := by ext; dsimp [β₀]; omega
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hsplit_α : ∀ α : Fin d,
        ((∑ β : Fin (len α - 1), qPair xi' α β) - (∑ β : Fin (len α - 1), qPair xj' α β)) =
        ((∑ β : Fin (len α - 1), qPair xi α β) - (∑ β : Fin (len α - 1), qPair xj α β)) +
        (if α = α₁ then
          t * (a α₁ β₀ * (xi (loCoord (π ⟨α₁, β₁⟩)) - xj (loCoord (π ⟨α₁, β₁⟩))))
        else 0) := by
      intro α
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      by_cases hα : α = α₁
      · rcases hα with rfl
        rw [ite_eq_left rfl]
        have hsplit_β : ∀ β : Fin (len α - 1),
            (qPair xi' α β - qPair xj' α β) = (qPair xi α β - qPair xj α β) +
              (if β = β₀ then
                t * (a α β₀ * (xi (loCoord (π ⟨α, β₁⟩)) - xj (loCoord (π ⟨α, β₁⟩))))
              else 0) := by
          intro β
          dsimp only [qPair]
          by_cases hβ : β = β₀
          · rcases hβ with rfl
            have hp1 : loCoord (π ⟨α, ⟨β₀.val, by omega⟩⟩) = s_star := rfl
            have hp2 : loCoord (π ⟨α, ⟨β₀.val + 1, by omega⟩⟩) = loCoord (π ⟨α, β₁⟩) := by
              rw [hβ₀_succ]
            have hne_succ : loCoord (π ⟨α, β₁⟩) ≠ s_star := by
              intro heq
              have hv : β₁.val = β₁.val - 1 :=
                congrArg (fun x : Σ γ : Fin d, Fin (len γ) ↦ x.2.val)
                  (π.injective (loCoord_inj heq))
              omega
            rw [hp1, hp2, hxi'_self, hxj'_self, hxi'_ne _ hne_succ, hxj'_ne _ hne_succ,
              hagree_star, ite_eq_left rfl]
            ring
          · rw [ite_eq_right hβ, add_zero]
            have hne1 : loCoord (π ⟨α, ⟨β.val, by omega⟩⟩) ≠ s_star := by
              intro heq
              have hv : β.val = β₁.val - 1 :=
                congrArg (fun x : Σ γ : Fin d, Fin (len γ) ↦ x.2.val)
                  (π.injective (loCoord_inj heq))
              exact hβ (Fin.ext hv)
            rw [hxi'_ne _ hne1, hxj'_ne _ hne1]
            by_cases hne2 : loCoord (π ⟨α, ⟨β.val + 1, by omega⟩⟩) = s_star
            · have hv : β.val + 1 = β₁.val - 1 :=
                congrArg (fun x : Σ γ : Fin d, Fin (len γ) ↦ x.2.val)
                  (π.injective (loCoord_inj hne2))
              have h1 : xi (loCoord (π ⟨α, ⟨β.val, by omega⟩⟩)) =
                  xj (loCoord (π ⟨α, ⟨β.val, by omega⟩⟩)) := by
                rw [hxi_eq, hxj_eq]
                exact hβ₁_min ⟨β.val, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
              rw [hne2, h1, hagree_star, hagree'_star, sub_self, sub_self]
            · rw [hxi'_ne _ hne2, hxj'_ne _ hne2]
        simp_rw [hsplit_β, Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq']
      · rw [ite_eq_right hα, add_zero]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        dsimp only [qPair]
        have hne1 : loCoord (π ⟨α, ⟨β.val, by omega⟩⟩) ≠ s_star := fun heq ↦
          hα (Sigma.ext_iff.mp (π.injective (loCoord_inj heq))).1
        have hne2 : loCoord (π ⟨α, ⟨β.val + 1, by omega⟩⟩) ≠ s_star := fun heq ↦
          hα (Sigma.ext_iff.mp (π.injective (loCoord_inj heq))).1
        rw [hxi'_ne _ hne1, hxj'_ne _ hne1, hxi'_ne _ hne2, hxj'_ne _ hne2]
    simp_rw [hsplit_α, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq', β₀]
  have h1 : qDigit q i (π ⟨α₁, β₁⟩).val = xi (loCoord (π ⟨α₁, β₁⟩)) := by
    rw [hxi_eq]; rfl
  have h2 : qDigit q j (π ⟨α₁, β₁⟩).val = xj (loCoord (π ⟨α₁, β₁⟩)) := by
    rw [hxj_eq]; rfl
  rw [h1, h2]
  change (quadT xi' + crossT xi' + polyT xi' + c₀ + n1T xi' + n2T xi' + c * pT p xi') -
      (quadT xj' + crossT xj' + polyT xj' + c₀ + n1T xj' + n2T xj' + c * pT p' xj') =
    ((quadT xi + crossT xi + polyT xi + c₀ + n1T xi + n2T xi + c * pT p xi) -
      (quadT xj + crossT xj + polyT xj + c₀ + n1T xj + n2T xj + c * pT p' xj)) +
      t * (a α₁ ⟨β₁.val - 1, by have := β₁.isLt; omega⟩ *
        (xi (loCoord (π ⟨α₁, β₁⟩)) - xj (loCoord (π ⟨α₁, β₁⟩))))
  linear_combination hquad_eq + hcross_eq + hpoly_eq + hn1_eq + hn2_eq + c * hp_eq

/-- Truncation-bound preservation for `mocsLength` under modular digit shifts at the predecessor
coordinate $\pi_{\alpha_1}(\beta_1 - 1)$ whenever $i < j < L$ agree on all top $v$ coordinates and
differ at $\pi_{\alpha_1}(\beta_1)$. -/
lemma mocs_case2_shift_lt {q m d d' v u u' topDigit : ℕ} (hq : 2 ≤ q)
    (hd'd : d' < d) (hv1 : 1 ≤ v) (hvm : v < m)
    (len : Fin d → ℕ) (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (hu'lt : u' < len ⟨d', hd'd⟩)
    (hu_eq : u = (∑ α : Fin d, if α.val < d' then len α else 0) + u')
    (hu_cond : ∀ α : Fin d, ∀ β : Fin (len α),
      (π ⟨α, β⟩).val < u ↔ (α.val < d' ∨ (α.val = d' ∧ β.val < u')))
    (htop_lt : topDigit < q) (midDigits : Fin (v - 1) → ℕ)
    (hmid_lt : ∀ k : Fin (v - 1), midDigits k < q)
    (i j : ℕ) (hij : i < j) (hjL : j < mocsLength q m v u topDigit midDigits)
    (hagree_hi : ∀ k : Fin v,
      qDigit q i (m - v + k.val) =
        qDigit q j (m - v + k.val))
    (α₁ : Fin d) (β₁ : Fin (len α₁)) (hβ₁_pos : 0 < β₁.val)
    (hβ₁_ne : qDigit q i (π ⟨α₁, β₁⟩).val ≠
      qDigit q j (π ⟨α₁, β₁⟩).val) (t : ZMod q) :
    qShiftDigit q m j (mocsPrevCoord (m := m) len π ⟨α₁, β₁⟩ hβ₁_pos) t <
      mocsLength q m v u topDigit midDigits := by
  set L := mocsLength q m v u topDigit midDigits
  have hLm : L < q ^ m := mocsLength_lt_pow hq hd'd hv1 hvm len π hu'lt hu_eq htop_lt
    midDigits hmid_lt
  have hj_m : j < q ^ m := lt_trans hjL hLm
  have hi_m : i < q ^ m := lt_trans hij hj_m
  let B := topDigit * q ^ (m - 1) + ∑ k : Fin (v - 1), midDigits k * q ^ (m - v + k.val)
  obtain ⟨Q_B, hB_raw, hQB⟩ := mocs_base_decomp hq hv1 hvm htop_lt midDigits hmid_lt
  have hB_eq : B = Q_B * q ^ (m - v) := hB_raw
  have hL_B : L = B + q ^ u := mocsLength_def q m v u topDigit midDigits
  set s_star := mocsPrevCoord (m := m) len π ⟨α₁, β₁⟩ hβ₁_pos
  have hs_lt_mv : s_star.val < m - v :=
    (π ⟨α₁, ⟨β₁.val - 1, by have := β₁.isLt; omega⟩⟩).isLt
  have hqmv_pos : 0 < q ^ (m - v) := pow_pos (by omega) (m - v)
  have hqdiv_eq : i / q ^ (m - v) = j / q ^ (m - v) := by
    apply eq_of_qDigit_eq (q := q) (by omega)
    intro k
    by_cases hkv : k < v
    · simpa only [qDigit_def, Nat.div_div_eq_div_mul, ← pow_add] using
        hagree_hi ⟨k, hkv⟩
    · have hdiv : ∀ z : ℕ, z < q ^ m → z / q ^ (m - v) < q ^ v := fun z hz ↦ by
        refine Nat.div_lt_of_lt_mul ?_
        rwa [← pow_add, Nat.sub_add_cancel (by omega)]
      have hpow : q ^ v ≤ q ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      rw [qDigit_eq_zero_of_lt (lt_of_lt_of_le (hdiv i hi_m) hpow),
        qDigit_eq_zero_of_lt (lt_of_lt_of_le (hdiv j hj_m) hpow)]
  set Q := i / q ^ (m - v)
  have hQi_le : Q * q ^ (m - v) ≤ i := Nat.div_mul_le_self i (q ^ (m - v))
  have hj_lt_Q1 : j < (Q + 1) * q ^ (m - v) := by
    have hmod := Nat.div_add_mod j (q ^ (m - v))
    have hrem : j % q ^ (m - v) < q ^ (m - v) := Nat.mod_lt j hqmv_pos
    rw [← hqdiv_eq, mul_comm (q ^ (m - v)) Q] at hmod
    rw [add_mul, one_mul]; omega
  have humv : u < m - v := mocs_u_lt_mv hd'd len π hu'lt hu_eq
  have hqu_lt : q ^ u < q ^ (m - v) := by
    have h1 : q ^ (u + 1) ≤ q ^ (m - v) := Nat.pow_le_pow_right (by omega) humv
    have h2 : q ^ u * 2 ≤ q ^ u * q := Nat.mul_le_mul_left (q ^ u) hq
    have hpos : 0 < q ^ u := pow_pos (by omega) u
    rw [pow_succ] at h1; omega
  have hL_eq : L = Q_B * q ^ (m - v) + q ^ u := by rw [hL_B, hB_eq]
  have hQ_le : Q ≤ Q_B := by
    by_contra hgt
    have hmul : (Q_B + 1) * q ^ (m - v) ≤ Q * q ^ (m - v) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [add_mul, one_mul] at hmul; omega
  rcases eq_or_lt_of_le hQ_le with rfl | hQ_lt
  · have hBi : B ≤ i := hB_eq.symm ▸ hQi_le
    have hBj : B ≤ j := le_trans hBi (le_of_lt hij)
    have hjB : j < B + q ^ u := hL_B ▸ hjL
    have hdvd_B : q ^ u ∣ B := by
      rw [hB_eq]; exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow q (by omega)) Q
    have hBm : B + q ^ u ≤ q ^ m := hL_B ▸ le_of_lt hLm
    have hs_lt_u : s_star.val < u := by
      have hdiff_lt_u : (π ⟨α₁, β₁⟩).val < u := by
        by_contra hge
        have hu_le : u ≤ (π ⟨α₁, β₁⟩).val := not_lt.mp hge
        have hpow_split : q ^ (π ⟨α₁, β₁⟩).val = q ^ u * q ^ ((π ⟨α₁, β₁⟩).val - u) := by
          rw [← pow_add, Nat.add_sub_cancel' hu_le]
        have hdiv_u : ∀ z : ℕ, B ≤ z → z < B + q ^ u → z / q ^ u = B / q ^ u := by
          intro z hz1 hz2
          rcases hdvd_B with ⟨K, hK⟩
          conv_lhs => rw [show z = q ^ u * K + (z - B) by omega]
          rw [Nat.mul_add_div (pow_pos (by omega) u), Nat.div_eq_of_lt (by omega), add_zero]
          conv_rhs => rw [hK]
          rw [Nat.mul_div_right K (pow_pos (by omega) u)]
        have hdig_eq : qDigit q i (π ⟨α₁, β₁⟩).val =
            qDigit q j (π ⟨α₁, β₁⟩).val := by
          rw [qDigit_def, qDigit_def, hpow_split,
            ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
            hdiv_u i hBi (lt_trans hij hjB), hdiv_u j hBj hjB]
        exact hβ₁_ne hdig_eq
      have hcond := (hu_cond α₁ β₁).mp hdiff_lt_u
      have hcond_star : α₁.val < d' ∨
          (α₁.val = d' ∧
            (⟨β₁.val - 1, by have := β₁.isLt; omega⟩ : Fin (len α₁)).val < u') := by
        rcases hcond with hlt | ⟨heq, hlt⟩
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, by dsimp; omega⟩
      exact (hu_cond α₁ ⟨β₁.val - 1, by have := β₁.isLt; omega⟩).mpr hcond_star
    have hmem := qShiftDigit_mem_Ico (by omega) hBj hjB hBm hdvd_B
      s_star hs_lt_u t
    rw [hL_B]; exact hmem.2
  · have hQ1_le : (Q + 1) * q ^ (m - v) ≤ B := by
      rw [hB_eq]; exact Nat.mul_le_mul_right _ hQ_lt
    have hshift_lt := qShiftDigit_lt_of_dvd (by omega) hj_lt_Q1 hj_m
      s_star hs_lt_mv (dvd_mul_left _ _) t
    have hB_le_L : B ≤ L := by rw [hL_B]; exact Nat.le_add_right _ _
    exact lt_of_lt_of_le hshift_lt (le_trans hQ1_le hB_le_L)

/-- Lexicographically minimal pair `p = ⟨α₁, β₁⟩` on which the base-$q$ digits of `i` and `j`
at coordinate `π p` disagree, given agreement on all `β = 0` coordinates and high coordinates. -/
noncomputable def mocsFirstDiff {q m d v : ℕ} (hq : 2 ≤ q) (hvm : v < m)
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (i j : ℕ) (hij : i < j) (hi_m : i < q ^ m) (hj_m : j < q ^ m)
    (hagree_lo : ∀ α : Fin d,
      qDigit q i (π ⟨α, ⟨0, hlen α⟩⟩).val =
        qDigit q j (π ⟨α, ⟨0, hlen α⟩⟩).val)
    (hagree_hi : ∀ k : Fin v,
      qDigit q i (m - v + k.val) =
        qDigit q j (m - v + k.val)) :
    Σ' p : (Σ α : Fin d, Fin (len α)),
      0 < p.2.val ∧
      (∀ α : Fin d, α < p.1 → ∀ β : Fin (len α),
        qDigit q i (π ⟨α, β⟩).val =
          qDigit q j (π ⟨α, β⟩).val) ∧
      (∀ β : Fin (len p.1), β < p.2 →
        qDigit q i (π ⟨p.1, β⟩).val =
          qDigit q j (π ⟨p.1, β⟩).val) ∧
      qDigit q i (π p).val ≠
        qDigit q j (π p).val := by
  classical
  have hex_α : ∃ α : Fin d, ∃ β : Fin (len α),
      qDigit q i (π ⟨α, β⟩).val ≠
        qDigit q j (π ⟨α, β⟩).val := by
    by_contra hall
    push Not at hall
    have hij_eq : i = j := eq_of_qDigit_eq (q := q) (by omega) fun s ↦ by
      by_cases hsm : s < m
      · by_cases hsmv : s < m - v
        · obtain ⟨⟨α, β⟩, hπ⟩ := π.surjective ⟨s, hsmv⟩
          have hs_eq : s = (π ⟨α, β⟩).val := (congrArg Fin.val hπ).symm
          rw [hs_eq]
          exact hall α β
        · rw [show s = m - v + (s - (m - v)) by omega]
          exact hagree_hi ⟨s - (m - v), by omega⟩
      · have hpow : q ^ m ≤ q ^ s := Nat.pow_le_pow_right (by omega) (by omega)
        rw [qDigit_eq_zero_of_lt (lt_of_lt_of_le hi_m hpow),
          qDigit_eq_zero_of_lt (lt_of_lt_of_le hj_m hpow)]
    omega
  let badα := (Finset.univ : Finset (Fin d)).filter (fun α ↦
    ∃ β : Fin (len α), qDigit q i (π ⟨α, β⟩).val ≠
      qDigit q j (π ⟨α, β⟩).val)
  have hbadα_ne : badα.Nonempty := by
    rcases hex_α with ⟨α, hα⟩; exact ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩⟩
  let α₁ := badα.min' hbadα_ne
  have hα₁_mem := Finset.mem_filter.mp (Finset.min'_mem badα hbadα_ne)
  have hα₁_min : ∀ α : Fin d, α < α₁ → ∀ β : Fin (len α),
      qDigit q i (π ⟨α, β⟩).val =
        qDigit q j (π ⟨α, β⟩).val := fun α hα β ↦ by
    by_contra hne
    exact absurd (lt_of_lt_of_le hα
      (Finset.min'_le badα α (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨β, hne⟩⟩))) (lt_irrefl _)
  let badβ := (Finset.univ : Finset (Fin (len α₁))).filter (fun β ↦
    qDigit q i (π ⟨α₁, β⟩).val ≠
      qDigit q j (π ⟨α₁, β⟩).val)
  have hbadβ_ne : badβ.Nonempty := by
    rcases hα₁_mem.2 with ⟨β, hβ⟩; exact ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩⟩
  let β₁ := badβ.min' hbadβ_ne
  have hβ₁_ne : qDigit q i (π ⟨α₁, β₁⟩).val ≠
      qDigit q j (π ⟨α₁, β₁⟩).val :=
    (Finset.mem_filter.mp (Finset.min'_mem badβ hbadβ_ne)).2
  have hβ₁_pos : 0 < β₁.val := by
    by_contra h0
    have hβ0 : β₁ = ⟨0, hlen α₁⟩ := Fin.ext (by dsimp; omega)
    exact hβ₁_ne (hβ0 ▸ hagree_lo α₁)
  have hβ₁_min : ∀ β : Fin (len α₁), β < β₁ →
      qDigit q i (π ⟨α₁, β⟩).val =
        qDigit q j (π ⟨α₁, β⟩).val := fun β hβ ↦ by
    by_contra hne
    exact absurd (lt_of_lt_of_le hβ
      (Finset.min'_le badβ β (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))) (lt_irrefl _)
  exact ⟨⟨α₁, β₁⟩, hβ₁_pos, hα₁_min, hβ₁_min, hβ₁_ne⟩

/-- At the predecessor coordinate $\pi_{\alpha_1}(\beta_1 - 1)$ of `mocsFirstDiff`, the base-$q$
digits of `i` and `j` agree. -/
lemma mocsFirstDiff_agree_prev {q m d v : ℕ} (hq : 2 ≤ q) (hvm : v < m)
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (i j : ℕ) (hij : i < j) (hi_m : i < q ^ m) (hj_m : j < q ^ m)
    (hagree_lo : ∀ α : Fin d,
      qDigit q i (π ⟨α, ⟨0, hlen α⟩⟩).val =
        qDigit q j (π ⟨α, ⟨0, hlen α⟩⟩).val)
    (hagree_hi : ∀ k : Fin v,
      qDigit q i (m - v + k.val) =
        qDigit q j (m - v + k.val)) :
    let fd := mocsFirstDiff hq hvm len hlen π i j hij hi_m hj_m hagree_lo hagree_hi
    qDigit q i (mocsPrevCoord (m := m) len π fd.1 fd.2.1).val =
      qDigit q j (mocsPrevCoord (m := m) len π fd.1 fd.2.1).val := by
  intro fd
  have hs_lt : fd.1.2.val - 1 < len fd.1.1 := by have := fd.1.2.isLt; omega
  exact fd.2.2.2.1 ⟨fd.1.2.val - 1, hs_lt⟩ (Fin.lt_def.mpr (Nat.sub_lt fd.2.1 Nat.zero_lt_one))

/-- Shifting both `i` and `j` by `t` at the predecessor coordinate of `mocsFirstDiff` leaves the
first differing coordinate pair `mocsFirstDiff` invariant. -/
lemma mocs_firstDiff_shift_invariant {q m d v : ℕ} (hq : 2 ≤ q) (hvm : v < m)
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin (m - v))
    (i j i' j' : ℕ) (hij : i < j) (hi_m : i < q ^ m) (hj_m : j < q ^ m)
    (hagree_lo : ∀ α : Fin d,
      qDigit q i (π ⟨α, ⟨0, hlen α⟩⟩).val =
        qDigit q j (π ⟨α, ⟨0, hlen α⟩⟩).val)
    (hagree_hi : ∀ k : Fin v,
      qDigit q i (m - v + k.val) =
        qDigit q j (m - v + k.val))
    (hij' : i' < j') (hi'_m : i' < q ^ m) (hj'_m : j' < q ^ m)
    (hagree'_lo : ∀ α : Fin d,
      qDigit q i' (π ⟨α, ⟨0, hlen α⟩⟩).val =
        qDigit q j' (π ⟨α, ⟨0, hlen α⟩⟩).val)
    (hagree'_hi : ∀ k : Fin v,
      qDigit q i' (m - v + k.val) =
        qDigit q j' (m - v + k.val))
    (t : ZMod q)
    (hi' : i' = qShiftDigit q m i
      (mocsPrevCoord (m := m) len π
        (mocsFirstDiff hq hvm len hlen π i j hij hi_m hj_m hagree_lo hagree_hi).1
        (mocsFirstDiff hq hvm len hlen π i j hij hi_m hj_m hagree_lo hagree_hi).2.1) t)
    (hj' : j' = qShiftDigit q m j
      (mocsPrevCoord (m := m) len π
        (mocsFirstDiff hq hvm len hlen π i j hij hi_m hj_m hagree_lo hagree_hi).1
        (mocsFirstDiff hq hvm len hlen π i j hij hi_m hj_m hagree_lo hagree_hi).2.1) t) :
    (mocsFirstDiff hq hvm len hlen π i' j' hij' hi'_m hj'_m hagree'_lo hagree'_hi).1 =
      (mocsFirstDiff hq hvm len hlen π i j hij hi_m hj_m hagree_lo hagree_hi).1 := by
  set fd := mocsFirstDiff hq hvm len hlen π i j hij hi_m hj_m hagree_lo hagree_hi
  set fd' := mocsFirstDiff hq hvm len hlen π i' j' hij' hi'_m hj'_m hagree'_lo hagree'_hi
  set s_star := mocsPrevCoord (m := m) len π fd.1 fd.2.1
  have hagree_star : qDigit q i s_star.val =
      qDigit q j s_star.val :=
    mocsFirstDiff_agree_prev hq hvm len hlen π i j hij hi_m hj_m hagree_lo hagree_hi
  have hpres : ∀ s : Fin (m - v),
      (qDigit q i' s.val = qDigit q j' s.val) ↔
      (qDigit q i s.val = qDigit q j s.val) := by
    intro s; rw [hi', hj']
    by_cases hss : loCoord (m := m) s = s_star
    · have hval : s.val = s_star.val := congrArg (Fin.val : Fin m → ℕ) hss
      rw [hval, qDigit_qShiftDigit_self (by omega),
        qDigit_qShiftDigit_self (by omega), hagree_star]; simp
    · change (qDigit q (qShiftDigit q m i s_star t)
          (loCoord (m := m) s).val =
        qDigit q (qShiftDigit q m j s_star t)
          (loCoord (m := m) s).val) ↔ _
      rw [qDigit_qShiftDigit_ne (by omega) hss,
        qDigit_qShiftDigit_ne (by omega) hss, loCoord_val]
  have hα_eq : fd'.1.1 = fd.1.1 := by
    apply le_antisymm
    · by_contra hgt
      exact fd.2.2.2.2 ((hpres (π fd.1)).mp (fd'.2.2.1 fd.1.1 (not_le.mp hgt) fd.1.2))
    · by_contra hgt
      exact fd'.2.2.2.2 ((hpres (π fd'.1)).mpr (fd.2.2.1 fd'.1.1 (not_le.mp hgt) fd'.1.2))
  have hpair : ∀ (p₁ p₂ : Σ α : Fin d, Fin (len α)), p₁.1 = p₂.1 →
      (∀ β : Fin (len p₁.1), β < p₁.2 → qDigit q i' (π ⟨p₁.1, β⟩).val =
        qDigit q j' (π ⟨p₁.1, β⟩).val) →
      qDigit q i' (π p₁).val ≠ qDigit q j' (π p₁).val →
      (∀ β : Fin (len p₂.1), β < p₂.2 → qDigit q i (π ⟨p₂.1, β⟩).val =
        qDigit q j (π ⟨p₂.1, β⟩).val) →
      qDigit q i (π p₂).val ≠ qDigit q j (π p₂).val →
      p₁ = p₂ := by
    rintro ⟨α₁', β₁'⟩ ⟨α₁, β₁⟩ hα hmin₁ hne₁ hmin₂ hne₂
    dsimp only at hα hmin₁ hmin₂; subst hα; congr 1
    apply le_antisymm
    · by_contra hgt; exact hne₂ ((hpres (π ⟨α₁', β₁⟩)).mp (hmin₁ β₁ (not_le.mp hgt)))
    · by_contra hgt; exact hne₁ ((hpres (π ⟨α₁', β₁'⟩)).mpr (hmin₂ β₁' (not_le.mp hgt)))
  exact hpair fd'.1 fd.1 hα_eq fd'.2.2.2.1 fd'.2.2.2.2 fd.2.2.2.1 fd.2.2.2.2

end Section3MOCSDiff

end Papers.arxiv_2308_04676
