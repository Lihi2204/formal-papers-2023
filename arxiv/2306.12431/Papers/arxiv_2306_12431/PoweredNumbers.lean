module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jörg Brüdern, Olivier Robert, "On the sum
   of two powered numbers", arXiv:2306.12431, https://arxiv.org/abs/2306.12431v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.PowerfulNumbers.Powered
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Radical.NatInt

import PaperLib.NumberTheory.SmoothNumbers.Basic
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

/-!
# Mazur's Powered Numbers and Counting Bounds

This module formalizes Mazur's sets $\mathcal{A}(\theta)$ of $\theta$-powered positive integers,
their prime-multiplicity index $i(m) = \log m / \log k(m)$ with respect to the squarefree kernel
$k(m)$, and the upper and lower counting bounds for
$S_\theta(x) = \#\{m \in \mathcal{A}(\theta) : m \le x\}$, following the opening setup of
Jörg Brüdern and Olivier Robert, *On the sum of two powered numbers* (`arXiv:2306.12431v1`).

* **Squarefree kernel**: for every nonzero $m \in \mathbb{N}$, `UniqueFactorizationMonoid.radical m`
  is the greatest squarefree divisor of $m$
  (`Papers.arxiv_2306_12431.le_radical_of_dvd_of_squarefree`,
  `Papers.arxiv_2306_12431.isGreatest_squarefree_dvd_radical`), realizing the paper's kernel
  $k(m)$.
* **Powered numbers and multiplicity index**: `Papers.arxiv_2306_12431.poweredNumbers` defines
  $\mathcal{A}(\theta) = \{m \in \mathbb{N} : \mathrm{IsPowered}(1/\theta, m)\} = \{m \in \mathbb{N}
  :
  0 < m \text{ and } k(m) \le m^\theta\}$ via `Nat.IsPowered`, with monotonicity, degenerate
  regimes ($\theta \le 0$ and $\theta \ge 1$), concrete membership and non-membership witnesses at
  $\theta = 1/2$, containment of $l$-th powers in $\mathcal{A}(1/l)$, and characterization via
  `Papers.arxiv_2306_12431.multiplicityIndex` ($i(m) \ge 1 / \theta$ for $m \ge 2$).
* **Counting bounds**: `Papers.arxiv_2306_12431.poweredNumberFinset` and
  `Papers.arxiv_2306_12431.poweredNumberCount` define $S_\theta(x)$ and establish both sides of
  $x^\theta \ll S_\theta(x) \ll_\varepsilon x^{\theta + \varepsilon}$: the explicit lower bound
  $\frac{1}{8} x^\theta \le S_\theta(x)$ for $0 < \theta \le 1$ and $x \ge 1$, and the upper bound
  $S_\theta(x) \le C_{\theta,\varepsilon} x^{\theta + \varepsilon}$ for $\theta > 0$,
  $\varepsilon > 0$, and $x \ge 1$, together with their asymptotic `=O[atTop]` forms.

## Main declarations

- `Papers.arxiv_2306_12431.le_radical_of_dvd_of_squarefree`,
  `Papers.arxiv_2306_12431.isGreatest_squarefree_dvd_radical`: characterization of `radical m`
  as the greatest squarefree divisor $k(m)$ of any nonzero $m \in \mathbb{N}$
- `Papers.arxiv_2306_12431.poweredNumbers`,
  `Papers.arxiv_2306_12431.mem_poweredNumbers_iff_isPowered`,
  `Papers.arxiv_2306_12431.mem_poweredNumbers_inv_iff_isPowered`,
  `Papers.arxiv_2306_12431.mem_poweredNumbers_iff`,
  `Papers.arxiv_2306_12431.mem_poweredNumbers_iff_of_pos`,
  `Papers.arxiv_2306_12431.poweredNumbers_mono`,
  `Papers.arxiv_2306_12431.poweredNumbers_eq_singleton_one_of_nonpos`,
  `Papers.arxiv_2306_12431.poweredNumbers_eq_pos_of_one_le`: Mazur's set $\mathcal{A}(\theta)$ and
  its order/regime properties
- `Papers.arxiv_2306_12431.four_mem_poweredNumbers_half`,
  `Papers.arxiv_2306_12431.eight_mem_poweredNumbers_half`,
  `Papers.arxiv_2306_12431.two_notMem_poweredNumbers_half`,
  `Papers.arxiv_2306_12431.six_notMem_poweredNumbers_half`,
  `Papers.arxiv_2306_12431.four_le_of_mem_poweredNumbers_half_of_two_le`: concrete witnesses and
  minimal nontrivial element bound in $\mathcal{A}(1/2)$
- `Papers.arxiv_2306_12431.pow_mem_poweredNumbers_inv`,
  `Papers.arxiv_2306_12431.multiplicityIndex`,
  `Papers.arxiv_2306_12431.one_le_multiplicityIndex`,
  `Papers.arxiv_2306_12431.multiplicityIndex_pow`,
  `Papers.arxiv_2306_12431.le_multiplicityIndex_pow`,
  `Papers.arxiv_2306_12431.mem_poweredNumbers_iff_inv_le_multiplicityIndex`: $l$-th powers in
  $\mathcal{A}(1/l)$ and prime-multiplicity index $i(m)$
- `Papers.arxiv_2306_12431.poweredNumberFinset`,
  `Papers.arxiv_2306_12431.poweredNumberCount`,
  `Papers.arxiv_2306_12431.one_div_eight_mul_rpow_le_poweredNumberCount`,
  `Papers.arxiv_2306_12431.rpow_isBigO_poweredNumberCount`,
  `Papers.arxiv_2306_12431.exists_poweredNumberCount_le_mul_rpow`,
  `Papers.arxiv_2306_12431.poweredNumberCount_isBigO_rpow_add`: counting function $S_\theta(x)$
  and two-sided power-saving density bounds

## Source correspondence

Corresponds to `main.tex` (`lines 287–298`):
- Squarefree kernel $k(m)$ (`line 288`):
  `Papers.arxiv_2306_12431.le_radical_of_dvd_of_squarefree`,
  `Papers.arxiv_2306_12431.isGreatest_squarefree_dvd_radical`
- Powered numbers $\mathcal{A}(\theta)$ and $l$-th power multiplicity index $i(m)$
  (`lines 288–294`): `Papers.arxiv_2306_12431.poweredNumbers`,
  `Papers.arxiv_2306_12431.mem_poweredNumbers_iff_isPowered`,
  `Papers.arxiv_2306_12431.mem_poweredNumbers_inv_iff_isPowered`,
  `Papers.arxiv_2306_12431.mem_poweredNumbers_iff`,
  `Papers.arxiv_2306_12431.mem_poweredNumbers_iff_of_pos`,
  `Papers.arxiv_2306_12431.poweredNumbers_mono`,
  `Papers.arxiv_2306_12431.pow_mem_poweredNumbers_inv`,
  `Papers.arxiv_2306_12431.multiplicityIndex`,
  `Papers.arxiv_2306_12431.one_le_multiplicityIndex`,
  `Papers.arxiv_2306_12431.multiplicityIndex_pow`,
  `Papers.arxiv_2306_12431.le_multiplicityIndex_pow`,
  `Papers.arxiv_2306_12431.mem_poweredNumbers_iff_inv_le_multiplicityIndex`
- Counting function $S_\theta(x)$ and `x^\theta \ll S_\theta(x) \ll x^{\theta + \varepsilon}`
  (`\label{simple}`, `lines 295–297`): `Papers.arxiv_2306_12431.poweredNumberFinset`,
  `Papers.arxiv_2306_12431.poweredNumberCount`,
  `Papers.arxiv_2306_12431.one_div_eight_mul_rpow_le_poweredNumberCount`,
  `Papers.arxiv_2306_12431.rpow_isBigO_poweredNumberCount`,
  `Papers.arxiv_2306_12431.exists_poweredNumberCount_le_mul_rpow`,
  `Papers.arxiv_2306_12431.poweredNumberCount_isBigO_rpow_add`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2306_12431

open UniqueFactorizationMonoid PaperLib

/-! ### Squarefree Kernel Characterization -/

section SquarefreeKernel

/-- Every squarefree divisor `d` of a nonzero natural number `m` is at most its squarefree kernel
`radical m`. -/
theorem le_radical_of_dvd_of_squarefree {d m : ℕ} (hm : m ≠ 0) (hd : d ∣ m)
    (hsq : Squarefree d) : d ≤ radical m := by
  have hd_rad : IsRadical d := (isRadical_iff_squarefree_of_ne_zero hsq.ne_zero).mpr hsq
  exact Nat.le_of_dvd (Nat.radical_pos m) ((dvd_radical_iff hd_rad hm).mpr hd)

/-- For every nonzero natural number `m`, `radical m` is the greatest squarefree divisor of `m`,
realizing the squarefree kernel $k(m)$. -/
theorem isGreatest_squarefree_dvd_radical {m : ℕ} (hm : m ≠ 0) :
    IsGreatest {d : ℕ | d ∣ m ∧ Squarefree d} (radical m) :=
  ⟨⟨radical_dvd_self, squarefree_radical⟩,
    fun _ hd ↦ le_radical_of_dvd_of_squarefree hm hd.1 hd.2⟩

end SquarefreeKernel

/-! ### Mazur's Powered Numbers $\mathcal{A}(\theta)$ and Multiplicity Index $i(m)$ -/

section PoweredNumbers

/-- Mazur's set $\mathcal{A}(\theta)$ of `θ`-powered positive integers, defined directly via
`Nat.IsPowered (1 / θ)` as `{m : ℕ | Nat.IsPowered (1 / θ) m}`. -/
def poweredNumbers (θ : ℝ) : Set ℕ :=
  {m : ℕ | Nat.IsPowered (1 / θ) m}

/-- Explicit set-builder definition of `Papers.arxiv_2306_12431.poweredNumbers`. -/
theorem poweredNumbers_def (θ : ℝ) :
    poweredNumbers θ = {m : ℕ | Nat.IsPowered (1 / θ) m} := by
  rfl

/-- Membership in `Papers.arxiv_2306_12431.poweredNumbers θ` is definitionally
`Nat.IsPowered (1 / θ)`. -/
theorem mem_poweredNumbers_iff_isPowered {θ : ℝ} {m : ℕ} :
    m ∈ poweredNumbers θ ↔ Nat.IsPowered (1 / θ) m := by
  rfl

/-- Membership in `Papers.arxiv_2306_12431.poweredNumbers (1 / k)` is equivalent to
`Nat.IsPowered k`. -/
theorem mem_poweredNumbers_inv_iff_isPowered {k : ℝ} {m : ℕ} :
    m ∈ poweredNumbers (1 / k) ↔ Nat.IsPowered k m := by
  rw [mem_poweredNumbers_iff_isPowered, one_div_one_div]

/-- Radical-inequality characterization of `Papers.arxiv_2306_12431.poweredNumbers θ`. -/
@[simp, grind =]
theorem mem_poweredNumbers_iff {θ : ℝ} {m : ℕ} :
    m ∈ poweredNumbers θ ↔ 0 < m ∧ (↑(radical m) : ℝ) ≤ (m : ℝ) ^ θ := by
  rw [mem_poweredNumbers_iff_isPowered, Nat.isPowered_iff, one_div_one_div]

/-- For `0 < θ`, positivity `0 < m` is automatic from `(↑(radical m) : ℝ) ≤ (m : ℝ) ^ θ` since
`radical 0 = 1` whereas `(0 : ℝ) ^ θ = 0`. -/
theorem mem_poweredNumbers_iff_of_pos {θ : ℝ} (hθ : 0 < θ) {m : ℕ} :
    m ∈ poweredNumbers θ ↔ (↑(radical m) : ℝ) ≤ (m : ℝ) ^ θ := by
  rw [mem_poweredNumbers_iff]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [radical_zero, Nat.cast_one, Nat.cast_zero, Real.zero_rpow hθ.ne'] at h
    linarith
  · exact hm

/-- Zero is not a `θ`-powered positive integer for any real exponent `θ`. -/
theorem zero_notMem_poweredNumbers (θ : ℝ) : 0 ∉ poweredNumbers θ := by
  simp

/-- One belongs to `Papers.arxiv_2306_12431.poweredNumbers θ` for every real exponent `θ`. -/
theorem one_mem_poweredNumbers (θ : ℝ) : 1 ∈ poweredNumbers θ := by
  simp

/-- The family `Papers.arxiv_2306_12431.poweredNumbers` is monotone in the exponent `θ`. -/
theorem poweredNumbers_mono {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    poweredNumbers θ₁ ⊆ poweredNumbers θ₂ := by
  intro m hm
  rw [mem_poweredNumbers_iff] at hm ⊢
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
  exact ⟨hm.1, hm.2.trans (Real.rpow_le_rpow_of_exponent_le hm1 hθ)⟩

/-- For `θ ≤ 0`, `1` is the unique `θ`-powered integer. -/
theorem poweredNumbers_eq_singleton_one_of_nonpos {θ : ℝ} (hθ : θ ≤ 0) :
    poweredNumbers θ = {1} := by
  ext m
  simp only [mem_poweredNumbers_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hm0, hm⟩ ↦ ?_, ?_⟩
  · by_contra hm_ne
    have hm2 : 2 ≤ m := by omega
    have hrad2 : (2 : ℝ) ≤ (↑(radical m) : ℝ) := by
      exact_mod_cast Nat.two_le_radical_iff.mpr hm2
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
    have hpow : (m : ℝ) ^ θ ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hm1 hθ
    linarith
  · rintro rfl
    simp

/-- For `1 ≤ θ`, `Papers.arxiv_2306_12431.poweredNumbers θ` consists of all positive natural
numbers. -/
theorem poweredNumbers_eq_pos_of_one_le {θ : ℝ} (hθ : 1 ≤ θ) :
    poweredNumbers θ = {m : ℕ | 0 < m} := by
  ext m
  rw [mem_poweredNumbers_iff, Set.mem_ofPred, and_iff_left_iff_imp]
  intro hm
  have hrad : (↑(radical m) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.radical_le_self_iff.mpr hm.ne'
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact hrad.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hm1 hθ)

/-- Every `l`-th power `m ^ l` of a positive integer `m` (with `0 < l`) belongs to
`Papers.arxiv_2306_12431.poweredNumbers (1 / l)`. -/
theorem pow_mem_poweredNumbers_inv {m l : ℕ} (hm : 0 < m) (hl : 0 < l) :
    m ^ l ∈ poweredNumbers (1 / (l : ℝ)) := by
  rw [mem_poweredNumbers_iff]
  refine ⟨pow_pos hm l, ?_⟩
  rw [radical_pow m hl.ne']
  have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have hrad : (↑(radical m) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.radical_le_self_iff.mpr hm.ne'
  have hpow : ((m ^ l : ℕ) : ℝ) ^ (1 / (l : ℝ)) = (m : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (m : ℝ) l, ← Real.rpow_mul (Nat.cast_nonneg m),
      mul_one_div_cancel hl_ne, Real.rpow_one]
  exact hpow ▸ hrad

/-- Every integer `m ≥ 2` in `Papers.arxiv_2306_12431.poweredNumbers (1 / 2)` satisfies
`4 ≤ m`. -/
theorem four_le_of_mem_poweredNumbers_half_of_two_le {m : ℕ}
    (hm : m ∈ poweredNumbers (1 / 2)) (h2 : 2 ≤ m) : 4 ≤ m := by
  rw [mem_poweredNumbers_iff] at hm
  have hrad2 : (2 : ℝ) ≤ (↑(radical m) : ℝ) := by
    exact_mod_cast Nat.two_le_radical_iff.mpr h2
  have hle : (2 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) := hrad2.trans hm.2
  have hsq : (2 : ℝ) ^ (2 : ℕ) ≤ ((m : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) hle 2
  rw [← Real.rpow_natCast ((m : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (Nat.cast_nonneg m)] at hsq
  have hexp : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [hexp, Real.rpow_one] at hsq
  exact_mod_cast (by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ)).trans_le hsq

/-- Concrete benchmark witness: `4 = 2 ^ 2` belongs to
`Papers.arxiv_2306_12431.poweredNumbers (1 / 2)`. -/
theorem four_mem_poweredNumbers_half : 4 ∈ poweredNumbers (1 / 2) := by
  simpa using pow_mem_poweredNumbers_inv (m := 2) (l := 2) (by decide) (by decide)

/-- Concrete benchmark witness: `8 = 2 ^ 3` belongs to
`Papers.arxiv_2306_12431.poweredNumbers (1 / 2)`. -/
theorem eight_mem_poweredNumbers_half : 8 ∈ poweredNumbers (1 / 2) := by
  have h8 : 8 ∈ poweredNumbers (1 / (3 : ℝ)) := by
    simpa using pow_mem_poweredNumbers_inv (m := 2) (l := 3) (by decide) (by decide)
  exact poweredNumbers_mono (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2) h8

/-- Concrete benchmark witness: `2` does not belong to
`Papers.arxiv_2306_12431.poweredNumbers (1 / 2)`. -/
theorem two_notMem_poweredNumbers_half : 2 ∉ poweredNumbers (1 / 2) := by
  intro h2
  have h4 := four_le_of_mem_poweredNumbers_half_of_two_le h2 le_rfl
  omega

/-- Concrete benchmark witness: the squarefree integer `6 = 2 * 3` does not belong to
`Papers.arxiv_2306_12431.poweredNumbers (1 / 2)`. -/
theorem six_notMem_poweredNumbers_half : 6 ∉ poweredNumbers (1 / 2) := by
  rw [mem_poweredNumbers_iff]
  rintro ⟨_, h6⟩
  have hsq6 : Squarefree (6 : ℕ) :=
    (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
      ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  have hrad6 : radical (6 : ℕ) = 6 :=
    le_antisymm (Nat.radical_le_self_iff.mpr (by decide))
      (le_radical_of_dvd_of_squarefree (by decide) dvd_rfl hsq6)
  rw [hrad6] at h6
  have hpow : (6 : ℝ) ^ (2 : ℕ) ≤ (((6 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) (by simpa using h6) 2
  rw [← Real.rpow_natCast (((6 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) 2,
    ← Real.rpow_mul (by positivity)] at hpow
  norm_num at hpow

/-- The prime-multiplicity index $i(m) = \log m / \log k(m)$ measuring average prime-factor
multiplicity relative to the squarefree kernel `radical m`. -/
noncomputable def multiplicityIndex (m : ℕ) : ℝ :=
  Real.log (m : ℝ) / Real.log (↑(radical m) : ℝ)

/-- Explicit definition of `Papers.arxiv_2306_12431.multiplicityIndex`. -/
theorem multiplicityIndex_def (m : ℕ) :
    multiplicityIndex m = Real.log (m : ℝ) / Real.log (↑(radical m) : ℝ) := by
  rfl

private lemma log_radical_pos {m : ℕ} (hm : 2 ≤ m) : 0 < Real.log (↑(radical m) : ℝ) := by
  have hrad : 2 ≤ radical m := Nat.two_le_radical_iff.mpr hm
  exact Real.log_pos (lt_of_lt_of_le one_lt_two (by exact_mod_cast hrad))

/-- For every integer `m ≥ 2`, the multiplicity index satisfies `1 ≤ multiplicityIndex m`. -/
theorem one_le_multiplicityIndex {m : ℕ} (hm : 2 ≤ m) : 1 ≤ multiplicityIndex m := by
  rw [multiplicityIndex_def, le_div_iff₀ (log_radical_pos hm), one_mul]
  have hrad_pos : (0 : ℝ) < (↑(radical m) : ℝ) := Nat.cast_pos.mpr (Nat.radical_pos m)
  have hrad_le : (↑(radical m) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.radical_le_self_iff.mpr (by omega)
  exact Real.log_le_log hrad_pos hrad_le

/-- For `m ≥ 2` and `l > 0`, raising `m` to the `l`-th power scales
`Papers.arxiv_2306_12431.multiplicityIndex` by `l`. -/
theorem multiplicityIndex_pow {m l : ℕ} (hm : 2 ≤ m) (hl : 0 < l) :
    multiplicityIndex (m ^ l) = (l : ℝ) * multiplicityIndex m := by
  have hlog : Real.log (↑(radical m) : ℝ) ≠ 0 := (log_radical_pos hm).ne'
  rw [multiplicityIndex_def, multiplicityIndex_def, radical_pow m hl.ne', div_eq_iff hlog,
    mul_assoc, div_mul_cancel₀ _ hlog, Nat.cast_pow, Real.log_pow]

/-- For `m ≥ 2` and `l > 0`, the multiplicity index of `m ^ l` is at least `l`
($i(m^l) \ge l$). -/
theorem le_multiplicityIndex_pow {m l : ℕ} (hm : 2 ≤ m) (hl : 0 < l) :
    (l : ℝ) ≤ multiplicityIndex (m ^ l) := by
  rw [multiplicityIndex_pow hm hl]
  exact le_mul_of_one_le_right (Nat.cast_nonneg l) (one_le_multiplicityIndex hm)

/-- For `0 < θ` and `2 ≤ m`, `m` belongs to `Papers.arxiv_2306_12431.poweredNumbers θ` if and
only if `1 / θ ≤ multiplicityIndex m`. -/
theorem mem_poweredNumbers_iff_inv_le_multiplicityIndex {θ : ℝ} (hθ : 0 < θ) {m : ℕ}
    (hm : 2 ≤ m) : m ∈ poweredNumbers θ ↔ 1 / θ ≤ multiplicityIndex m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrad_pos : (0 : ℝ) < (↑(radical m) : ℝ) := Nat.cast_pos.mpr (Nat.radical_pos m)
  have hlog_pos : 0 < Real.log (↑(radical m) : ℝ) := log_radical_pos hm
  rw [mem_poweredNumbers_iff_of_pos hθ, multiplicityIndex_def,
    ← Real.log_le_log_iff hrad_pos (Real.rpow_pos_of_pos hm_pos θ),
    Real.log_rpow hm_pos, div_le_div_iff₀ hθ hlog_pos, one_mul, mul_comm]

end PoweredNumbers

/-! ### Counting Function $S_\theta(x)$ and Two-Sided Power Bounds -/

section CountingBounds

/-- The finite set of `θ`-powered positive integers not exceeding `x`. -/
noncomputable def poweredNumberFinset (θ x : ℝ) : Finset ℕ :=
  @Finset.filter ℕ (fun m ↦ m ∈ poweredNumbers θ) (Classical.decPred _) (Finset.Icc 1 ⌊x⌋₊)

/-- Explicit definition of `Papers.arxiv_2306_12431.poweredNumberFinset`. -/
theorem poweredNumberFinset_def (θ x : ℝ) :
    poweredNumberFinset θ x =
      @Finset.filter ℕ (fun m ↦ m ∈ poweredNumbers θ) (Classical.decPred _)
        (Finset.Icc 1 ⌊x⌋₊) := by
  rfl

@[simp, grind =]
theorem mem_poweredNumberFinset_iff {θ x : ℝ} {m : ℕ} :
    m ∈ poweredNumberFinset θ x ↔ m ∈ poweredNumbers θ ∧ (m : ℝ) ≤ x := by
  rw [poweredNumberFinset_def,
    @Finset.mem_filter ℕ (fun m ↦ m ∈ poweredNumbers θ) (Classical.decPred _), Finset.mem_Icc]
  refine ⟨fun ⟨⟨hm1, hmx⟩, hm⟩ ↦ ⟨hm, ?_⟩, fun ⟨hm, hmx⟩ ↦ ⟨⟨hm.1, Nat.le_floor hmx⟩, hm⟩⟩
  have hx0 : 0 ≤ x := by
    by_contra hx_neg
    push Not at hx_neg
    rw [Nat.floor_of_nonpos hx_neg.le] at hmx
    omega
  exact (Nat.le_floor_iff hx0).mp hmx

/-- Counting function $S_\theta(x) = \#\{m \in \mathcal{A}(\theta) : m \le x\}$ of `θ`-powered
positive integers not exceeding `x`. -/
noncomputable def poweredNumberCount (θ x : ℝ) : ℕ :=
  (poweredNumberFinset θ x).card

/-- Explicit definition of `Papers.arxiv_2306_12431.poweredNumberCount`. -/
theorem poweredNumberCount_def (θ x : ℝ) :
    poweredNumberCount θ x = (poweredNumberFinset θ x).card := by
  rfl

@[simp, grind =]
theorem poweredNumberCount_eq_card (θ x : ℝ) :
    poweredNumberCount θ x = (poweredNumberFinset θ x).card := by
  rfl

/-- For `x < 1`, there are no `θ`-powered positive integers at most `x`, so
`poweredNumberCount θ x = 0`. -/
theorem poweredNumberCount_eq_zero_of_lt_one {θ x : ℝ} (hx : x < 1) :
    poweredNumberCount θ x = 0 := by
  rw [poweredNumberCount_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro m hm
  rw [mem_poweredNumberFinset_iff] at hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1.1
  linarith

/-- At `x = 1`, `1` is the unique `θ`-powered integer at most `1`, so
`poweredNumberCount θ 1 = 1` for every `θ : ℝ`. -/
theorem poweredNumberCount_one (θ : ℝ) : poweredNumberCount θ 1 = 1 := by
  have hfin : poweredNumberFinset θ 1 = {1} := by
    ext m
    rw [mem_poweredNumberFinset_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hm, hmx⟩ ↦ ?_, ?_⟩
    · have hm0 : 0 < m := hm.1
      have hm1 : m ≤ 1 := by exact_mod_cast hmx
      omega
    · rintro rfl
      exact ⟨one_mem_poweredNumbers θ, by norm_num⟩
  rw [poweredNumberCount_eq_card, hfin, Finset.card_singleton]

/-- For fixed `x : ℝ`, `Papers.arxiv_2306_12431.poweredNumberCount` is monotone in the exponent
`θ`. -/
theorem poweredNumberCount_mono_left {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) (x : ℝ) :
    poweredNumberCount θ₁ x ≤ poweredNumberCount θ₂ x := by
  rw [poweredNumberCount_eq_card, poweredNumberCount_eq_card]
  refine Finset.card_le_card fun m hm ↦ ?_
  rw [mem_poweredNumberFinset_iff] at hm ⊢
  exact ⟨poweredNumbers_mono hθ hm.1, hm.2⟩

/-- For fixed `θ : ℝ`, `Papers.arxiv_2306_12431.poweredNumberCount` is monotone in the upper
bound `x`. -/
theorem poweredNumberCount_mono_right (θ : ℝ) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) :
    poweredNumberCount θ x₁ ≤ poweredNumberCount θ x₂ := by
  rw [poweredNumberCount_eq_card, poweredNumberCount_eq_card]
  refine Finset.card_le_card fun m hm ↦ ?_
  rw [mem_poweredNumberFinset_iff] at hm ⊢
  exact ⟨hm.1, hm.2.trans hx⟩

/-- Dyadic choice helper: for every real `z ≥ 1`, there exists an exponent `r ≥ 1` such that
`2 * z ≤ 2 ^ r < 4 * z`. -/
private lemma exists_two_pow_Ico_of_one_le {z : ℝ} (hz : 1 ≤ z) :
    ∃ r : ℕ, 1 ≤ r ∧ 2 * z ≤ (2 : ℝ) ^ r ∧ (2 : ℝ) ^ r < 4 * z := by
  classical
  have hex : ∃ k : ℕ, 2 * z ≤ (2 : ℝ) ^ (k + 1) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * z)
    refine ⟨N, hN.le.trans ?_⟩
    have hpow : N < 2 ^ (N + 1) :=
      Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self N))
    exact_mod_cast hpow.le
  let k := Nat.find hex
  refine ⟨k + 1, Nat.succ_pos k, Nat.find_spec hex, ?_⟩
  rcases eq_or_ne k 0 with hk0 | hk_ne
  · rw [hk0]
    norm_num
    linarith
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    have hmin : ¬ (2 * z ≤ (2 : ℝ) ^ (j + 1)) := Nat.find_min hex (by omega)
    push Not at hmin
    have hstep : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ (j + 1) := by
      rw [hj, Nat.succ_eq_add_one]
      ring
    linarith

/-- Explicit lower bound for $S_\theta(x)$: for all `0 < θ ≤ 1` and `x ≥ 1`,
`(1 / 8) * x ^ θ ≤ S_θ(x)`. -/
theorem one_div_eight_mul_rpow_le_poweredNumberCount {θ x : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hx : 1 ≤ x) : (1 / 8 : ℝ) * x ^ θ ≤ (poweredNumberCount θ x : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  by_cases hx4 : x ^ θ < 4
  · have h1_mem : 1 ∈ poweredNumberFinset θ x :=
      mem_poweredNumberFinset_iff.mpr ⟨one_mem_poweredNumbers θ, by simpa using hx⟩
    have hcard : 1 ≤ poweredNumberCount θ x :=
      poweredNumberCount_eq_card θ x ▸ Finset.one_le_card.mpr ⟨1, h1_mem⟩
    have hcard_real : (1 : ℝ) ≤ (poweredNumberCount θ x : ℝ) := by exact_mod_cast hcard
    linarith
  · push Not at hx4
    have hz1 : 1 ≤ x ^ (1 - θ) := Real.one_le_rpow hx (sub_nonneg.mpr hθ₁)
    obtain ⟨r, hr1, hr_lo, hr_hi⟩ := exists_two_pow_Ico_of_one_le hz1
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    let y : ℝ := x / (2 : ℝ) ^ r
    let Q : ℕ := ⌊y⌋₊
    have hy_gt : x ^ θ / 4 < y := by
      have hprod : x ^ θ * (4 * x ^ (1 - θ)) = 4 * x := by
        calc
          x ^ θ * (4 * x ^ (1 - θ)) = 4 * (x ^ θ * x ^ (1 - θ)) := by ring
          _ = 4 * x ^ (θ + (1 - θ)) := by rw [← Real.rpow_add hx_pos]
          _ = 4 * x := by rw [add_sub_cancel, Real.rpow_one]
      have h4z_pos : 0 < 4 * x ^ (1 - θ) := by positivity
      calc
        x ^ θ / 4 = x / (4 * x ^ (1 - θ)) := by
          rw [div_eq_div_iff (by norm_num) h4z_pos.ne']
          linarith
        _ < x / (2 : ℝ) ^ r := div_lt_div_of_pos_left hx_pos h2r_pos hr_hi
    have hy1 : 1 ≤ y := by linarith
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by
      exact_mod_cast (Nat.one_le_floor_iff y).mpr hy1
    have hy_lt : y < (Q : ℝ) + 1 := Nat.lt_floor_add_one y
    have hQ_lo : (1 / 8 : ℝ) * x ^ θ ≤ (Q : ℝ) := by linarith
    have hcard_le : Q ≤ poweredNumberCount θ x := by
      rw [poweredNumberCount_eq_card]
      have hQ_card : (Finset.Icc 1 Q).card = Q := by simp
      rw [← hQ_card]
      refine Finset.card_le_card_of_injOn (fun q ↦ 2 ^ r * q) (fun q hq ↦ ?_)
        (fun _ _ _ _ h ↦ mul_left_cancel₀ (pow_ne_zero r two_ne_zero) h)
      rw [Finset.mem_coe, Finset.mem_Icc] at hq
      rw [Finset.mem_coe, mem_poweredNumberFinset_iff, mem_poweredNumbers_iff_of_pos hθ₀]
      dsimp only
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.1
      have hq_real : (q : ℝ) ≤ y := (Nat.le_floor_iff (by positivity)).mp hq.2
      let M : ℝ := ((2 ^ r * q : ℕ) : ℝ)
      have hM_eq : M = (2 : ℝ) ^ r * (q : ℝ) := by
        dsimp [M]
        push_cast
        rfl
      have hM_pos : 0 < M := by
        rw [hM_eq]
        positivity
      have hMx : M ≤ x := by
        rw [hM_eq]
        exact (mul_le_mul_of_nonneg_left hq_real h2r_pos.le).trans_eq
          (mul_div_cancel₀ x h2r_pos.ne')
      have hrad_nat : radical (2 ^ r * q) ≤ 2 * q := by
        have hdvd : radical (2 ^ r * q) ∣ radical (2 ^ r) * radical q := radical_mul_dvd
        rw [radical_pow_of_prime Nat.prime_two.prime (by omega), normalize_eq] at hdvd
        exact (Nat.le_of_dvd (Nat.mul_pos two_pos (Nat.radical_pos q)) hdvd).trans
          (Nat.mul_le_mul_left 2 (Nat.radical_le_self_iff.mpr (by omega)))
      have hrad_real : (↑(radical (2 ^ r * q)) : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hrad_nat
      have h2q_le : 2 * (q : ℝ) ≤ M ^ θ := by
        have hM_sub : M ^ (1 - θ) ≤ x ^ (1 - θ) :=
          Real.rpow_le_rpow hM_pos.le hMx (sub_nonneg.mpr hθ₁)
        have h2M_sub : 2 * M ^ (1 - θ) ≤ (2 : ℝ) ^ r := by linarith
        have hM_split : M ^ (1 - θ) * M ^ θ = M := by
          rw [← Real.rpow_add hM_pos, sub_add_cancel, Real.rpow_one]
        have hmul : (2 : ℝ) ^ r * (2 * (q : ℝ)) ≤ (2 : ℝ) ^ r * M ^ θ :=
          calc
            (2 : ℝ) ^ r * (2 * (q : ℝ)) = 2 * M := by rw [hM_eq]; ring
            _ = (2 * M ^ (1 - θ)) * M ^ θ := by rw [mul_assoc, hM_split]
            _ ≤ (2 : ℝ) ^ r * M ^ θ := mul_le_mul_of_nonneg_right h2M_sub (by positivity)
        exact le_of_mul_le_mul_left hmul h2r_pos
      exact ⟨hrad_real.trans h2q_le, hMx⟩
    exact hQ_lo.trans (by exact_mod_cast hcard_le)

/-- Asymptotic lower bound $x^\theta = O(S_\theta(x))$ as $x \to \infty$ for `0 < θ ≤ 1`. -/
theorem rpow_isBigO_poweredNumberCount {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) :
    (fun x : ℝ ↦ x ^ θ) =O[Filter.atTop] (fun x : ℝ ↦ (poweredNumberCount θ x : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 8 (Filter.eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩)
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  linarith [one_div_eight_mul_rpow_le_poweredNumberCount hθ₀ hθ₁ hx]

/-- Local Euler-factor bound for primes dividing `d`, splitting at `P = ⌊2 ^ (1 / ε)⌋₊ + 1`. -/
private lemma euler_factor_rpow_neg_le {ε : ℝ} (hε : 0 < ε) {d p : ℕ} (hp : p ∈ d.primeFactors) :
    (1 - (p : ℝ) ^ (-ε))⁻¹ ≤
      (if p < ⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1 then (1 - (2 : ℝ) ^ (-ε))⁻¹ else 1) * 2 := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
  have h2_neg : (2 : ℝ) ^ (-ε) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hε)
  have hp_le_2 : (p : ℝ) ^ (-ε) ≤ (2 : ℝ) ^ (-ε) :=
    Real.rpow_le_rpow_of_nonpos two_pos hp2 (neg_nonpos.mpr hε.le)
  split_ifs with hlt
  · have hsub_pos : 0 < 1 - (2 : ℝ) ^ (-ε) := sub_pos.mpr h2_neg
    have hinv_le : (1 - (p : ℝ) ^ (-ε))⁻¹ ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ :=
      inv_anti₀ hsub_pos (by linarith)
    have hinv_pos : 0 < (1 - (2 : ℝ) ^ (-ε))⁻¹ := inv_pos.mpr hsub_pos
    linarith
  · rw [one_mul]
    have hgt : (2 : ℝ) ^ (1 / ε) < (p : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.not_lt.mp hlt)
    have h2_le_pε : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc
        (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hgt.le hε.le
    have hp_neg_le : (p : ℝ) ^ (-ε) ≤ 1 / 2 := by
      rw [Real.rpow_neg (by positivity), one_div]
      exact inv_anti₀ two_pos h2_le_pε
    calc
      (1 - (p : ℝ) ^ (-ε))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 2 := by norm_num

/-- Uniform upper bound on `(d : ℝ) ^ (-ε) * ∑ e ∈ Nat.radicalSmoothIcc d H, (e : ℝ) ^ (-ε)`
independent of `d ≥ 1` and `H`. -/
private lemma rpow_neg_mul_sum_radicalSmoothIcc_le {ε : ℝ} (hε : 0 < ε) {d : ℕ} (hd : 1 ≤ d)
    (H : ℕ) :
    (d : ℝ) ^ (-ε) * (∑ e ∈ Nat.radicalSmoothIcc d H, (e : ℝ) ^ (-ε)) ≤
      ((1 - (2 : ℝ) ^ (-ε))⁻¹) ^ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1) * Nat.divisorRpowBoundConst ε := by
  let P : ℕ := ⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1
  let A : ℝ := (1 - (2 : ℝ) ^ (-ε))⁻¹
  have h2_neg : (2 : ℝ) ^ (-ε) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hε)
  have h2_pos : 0 < (2 : ℝ) ^ (-ε) := by positivity
  have hA_one : 1 ≤ A := by
    dsimp [A]
    rw [one_le_inv₀ (by linarith)]
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hprod_small : (∏ p ∈ d.primeFactors, (if p < P then A else 1)) ≤ A ^ P := by
    rw [← Finset.prod_filter]
    simpa using Finset.prod_le_prod_of_subset_of_one_le₀
      (fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      (fun _ _ ↦ zero_le_one.trans hA_one) (fun _ _ _ ↦ hA_one)
  have h2pow_div : (2 : ℝ) ^ d.primeFactors.card ≤ (d.divisors.card : ℝ) := by
    exact_mod_cast Nat.two_pow_card_primeFactors_le_card_divisors (by omega)
  have htau : (d.divisors.card : ℝ) ≤ Nat.divisorRpowBoundConst ε * (d : ℝ) ^ ε :=
    Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε d
  have heuler : ∑ e ∈ Nat.radicalSmoothIcc d H, (e : ℝ) ^ (-ε) ≤
      A ^ P * Nat.divisorRpowBoundConst ε * (d : ℝ) ^ ε := by
    calc
      ∑ e ∈ Nat.radicalSmoothIcc d H, (e : ℝ) ^ (-ε)
        ≤ ∏ p ∈ d.primeFactors, (1 - (p : ℝ) ^ (-ε))⁻¹ :=
          Nat.sum_radicalSmoothIcc_rpow_neg_le_prod_inv_one_sub hd H hε
      _ ≤ ∏ p ∈ d.primeFactors, ((if p < P then A else 1) * 2) := by
          refine Finset.prod_le_prod₀ (fun p hp ↦ ?_)
            (fun p hp ↦ euler_factor_rpow_neg_le hε hp)
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          have hp_lt1 : (p : ℝ) ^ (-ε) < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (neg_lt_zero.mpr hε)
          exact inv_nonneg.mpr (sub_nonneg.mpr hp_lt1.le)
      _ = (∏ p ∈ d.primeFactors, (if p < P then A else 1)) * (2 : ℝ) ^ d.primeFactors.card := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ A ^ P * (d.divisors.card : ℝ) :=
          mul_le_mul hprod_small h2pow_div (by positivity) (by positivity)
      _ ≤ A ^ P * (Nat.divisorRpowBoundConst ε * (d : ℝ) ^ ε) :=
          mul_le_mul_of_nonneg_left htau (by positivity)
      _ = A ^ P * Nat.divisorRpowBoundConst ε * (d : ℝ) ^ ε := by ring
  calc
    (d : ℝ) ^ (-ε) * (∑ e ∈ Nat.radicalSmoothIcc d H, (e : ℝ) ^ (-ε))
      ≤ (d : ℝ) ^ (-ε) * (A ^ P * Nat.divisorRpowBoundConst ε * (d : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left heuler (by positivity)
    _ = A ^ P * Nat.divisorRpowBoundConst ε * ((d : ℝ) ^ (-ε) * (d : ℝ) ^ ε) := by ring
    _ = A ^ P * Nat.divisorRpowBoundConst ε := by
        rw [← Real.rpow_add hd_pos, neg_add_cancel, Real.rpow_zero, mul_one]

/-- Upper bound for $S_\theta(x)$: for every `θ > 0` and `ε > 0`, there exists `C > 0` such that
`S_θ(x) ≤ C * x ^ (θ + ε)` for all `x ≥ 1`. -/
theorem exists_poweredNumberCount_le_mul_rpow {θ ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → (poweredNumberCount θ x : ℝ) ≤ C * x ^ (θ + ε) := by
  let K : ℝ :=
    ((1 - (2 : ℝ) ^ (-ε))⁻¹) ^ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1) * Nat.divisorRpowBoundConst ε
  have h2_neg : (2 : ℝ) ^ (-ε) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hε)
  have hsub_pos : 0 < 1 - (2 : ℝ) ^ (-ε) := sub_pos.mpr h2_neg
  have hdiv_pos : 0 < Nat.divisorRpowBoundConst ε := Nat.divisorRpowBoundConst_pos hε
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, fun x hx ↦ ?_⟩
  classical
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  let H : ℕ := ⌊x⌋₊
  let D : ℕ := ⌊x ^ θ⌋₊
  let f : ℕ → Σ _ : ℕ, ℕ := fun m ↦ ⟨radical m, m / radical m⟩
  let S : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 D).sigma (fun d ↦ Nat.radicalSmoothIcc d H)
  have hf_inj : Set.InjOn f (poweredNumberFinset θ x) := by
    intro m₁ _ m₂ _ h
    have h1 : (f m₁).1 = (f m₂).1 := congr_arg Sigma.fst h
    have h2 : (f m₁).2 = (f m₂).2 := eq_of_heq (Sigma.ext_iff.mp h).2
    calc
      m₁ = (f m₁).1 * (f m₁).2 := (Nat.mul_div_cancel' radical_dvd_self).symm
      _ = (f m₂).1 * (f m₂).2 := by rw [h1, h2]
      _ = m₂ := Nat.mul_div_cancel' radical_dvd_self
  have hf_sub : (poweredNumberFinset θ x).image f ⊆ S := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩
    rw [mem_poweredNumberFinset_iff, mem_poweredNumbers_iff] at hm
    rcases hm with ⟨⟨hm0, hrad_le⟩, hmx⟩
    have hm_eq : radical m * (m / radical m) = m := Nat.mul_div_cancel' radical_dvd_self
    have he_ne : m / radical m ≠ 0 := right_ne_zero_of_mul (hm_eq ▸ hm0.ne')
    rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_radicalSmoothIcc, Nat.isRadicalSmooth_iff]
    dsimp [f]
    refine ⟨⟨Nat.radical_pos m, ?_⟩, ⟨Nat.pos_of_ne_zero he_ne, ?_⟩, ?_⟩
    · exact Nat.le_floor (hrad_le.trans (Real.rpow_le_rpow (Nat.cast_nonneg m) hmx hθ.le))
    · exact (Nat.div_le_self m _).trans (Nat.le_floor hmx)
    · intro p hp hpe
      exact (dvd_radical_iff_of_irreducible hp hm0.ne').mpr
        (hpe.trans (Nat.div_dvd_of_dvd radical_dvd_self))
  have hterm : ∀ m ∈ poweredNumberFinset θ x,
      (1 : ℝ) ≤ x ^ ε * (((f m).1 : ℝ) ^ (-ε) * (((f m).2 : ℝ) ^ (-ε))) := by
    intro m hm
    rw [mem_poweredNumberFinset_iff, mem_poweredNumbers_iff] at hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm.1.1
    have hm_rpow : (m : ℝ) ^ ε ≤ x ^ ε := Real.rpow_le_rpow hm_pos.le hm.2 hε.le
    have hm_prod : (((f m).1 : ℝ) ^ (-ε) * (((f m).2 : ℝ) ^ (-ε))) = (m : ℝ) ^ (-ε) := by
      rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul]
      dsimp [f]
      rw [Nat.mul_div_cancel' radical_dvd_self]
    rw [hm_prod]
    calc
      (1 : ℝ) = (m : ℝ) ^ ε * (m : ℝ) ^ (-ε) := by
        rw [← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero]
      _ ≤ x ^ ε * (m : ℝ) ^ (-ε) := mul_le_mul_of_nonneg_right hm_rpow (by positivity)
  have hD_le : (D : ℝ) ≤ x ^ θ := Nat.floor_le (by positivity)
  calc
    (poweredNumberCount θ x : ℝ)
      = ∑ _m ∈ poweredNumberFinset θ x, (1 : ℝ) := by
          rw [poweredNumberCount_eq_card, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ m ∈ poweredNumberFinset θ x,
          x ^ ε * (((f m).1 : ℝ) ^ (-ε) * (((f m).2 : ℝ) ^ (-ε))) :=
        Finset.sum_le_sum hterm
    _ = x ^ ε * ∑ m ∈ poweredNumberFinset θ x,
          (((f m).1 : ℝ) ^ (-ε) * (((f m).2 : ℝ) ^ (-ε))) :=
        (Finset.mul_sum _ _ _).symm
    _ = x ^ ε * ∑ z ∈ (poweredNumberFinset θ x).image f,
          ((z.1 : ℝ) ^ (-ε) * ((z.2 : ℝ) ^ (-ε))) := by
        rw [Finset.sum_image (f := fun z : Σ _ : ℕ, ℕ ↦ (z.1 : ℝ) ^ (-ε) * (z.2 : ℝ) ^ (-ε))
          hf_inj]
    _ ≤ x ^ ε * ∑ z ∈ S, ((z.1 : ℝ) ^ (-ε) * ((z.2 : ℝ) ^ (-ε))) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hf_sub fun _ _ _ ↦ by positivity)
          (by positivity)
    _ = x ^ ε * ∑ d ∈ Finset.Icc 1 D,
          ((d : ℝ) ^ (-ε) * ∑ e ∈ Nat.radicalSmoothIcc d H, (e : ℝ) ^ (-ε)) := by
        dsimp only [S]
        rw [Finset.sum_sigma]
        simp_rw [Finset.mul_sum]
    _ ≤ x ^ ε * ∑ _d ∈ Finset.Icc 1 D, K := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd ↦ ?_) (by positivity)
        exact rpow_neg_mul_sum_radicalSmoothIcc_le hε (Finset.mem_Icc.mp hd).1 H
    _ = x ^ ε * ((D : ℝ) * K) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ x ^ ε * (x ^ θ * K) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD_le hK_pos.le) (by positivity)
    _ = K * (x ^ θ * x ^ ε) := by ring
    _ = K * x ^ (θ + ε) := by rw [← Real.rpow_add hx_pos]

/-- Asymptotic upper bound $S_\theta(x) = O(x^{\theta + \varepsilon})$ as $x \to \infty$ for every
`θ > 0` and `ε > 0`. -/
theorem poweredNumberCount_isBigO_rpow_add {θ ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε) :
    (fun x : ℝ ↦ (poweredNumberCount θ x : ℝ)) =O[Filter.atTop] (fun x : ℝ ↦ x ^ (θ + ε)) := by
  obtain ⟨C, _, hbound⟩ := exists_poweredNumberCount_le_mul_rpow hθ hε
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩)
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hbound x hx

end CountingBounds

end Papers.arxiv_2306_12431
