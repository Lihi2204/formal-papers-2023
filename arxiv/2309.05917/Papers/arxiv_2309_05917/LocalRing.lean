module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacques Peyriere, Fengxia Liu, Zhiyong
   Zheng, Zixian Gong, "Public key cryptosystems based on Iterated Functions Systems",
   arXiv:2309.05917, https://arxiv.org/abs/2309.05917. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05917.IFS
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Localization Subring $\mathcal{R}_p$, Residue Sections, and Polynomial Reduction

Formalization of Section 2.1 (`main.tex:119-145`, Eq. `\ref{ring}`) and the symmetric residue
operator `mods p` (`main.tex:309`) of Peyriere, Liu, Zheng, and Gong, *Public key cryptosystems
based on Iterated Functions Systems* (`arXiv:2309.05917`).

## Main definitions

* `Papers.arxiv_2309_05917.remP`: the canonical residue section $\mathrm{rem}_p : \mathbb{F}_p
  \to \{0, 1, \dots, p - 1\} \subset \mathbb{Z}$ (`main.tex:123`).
* `Papers.arxiv_2309_05917.modsP`: the centered residue section $\mathrm{mods}\ p : \mathbb{F}_p
  \to \mathbb{Z}$ with $|b| < p / 2$ for odd $p$ (`main.tex:309`).
* `Papers.arxiv_2309_05917.localSubring`: the subring $\mathcal{R}_p \subset \mathbb{Q}$ of
  rationals with denominator coprime to $p$ (Eq. `\ref{ring}`, `main.tex:127`).
* `Papers.arxiv_2309_05917.psi`: the reduction homomorphism $\psi : \mathcal{R}_p \to+*
  \mathbb{F}_p$ extending $\varphi : \mathbb{Z} \to \mathbb{F}_p$ (`main.tex:130-135`).
* `Papers.arxiv_2309_05917.psiPoly`: the polynomial extension $\psi : \mathcal{R}_p[x] \to+*
  \mathbb{F}_p[x]$ (`main.tex:137-142`).
* `Papers.arxiv_2309_05917.polyIfsEval`: iterated composition $\Phi_{P, w}$ of polynomial maps.

## Main results

* `Papers.arxiv_2309_05917.mem_localSubring_iff_coprime_den`: $r \in \mathcal{R}_p \iff
  \gcd(r.\mathrm{den}, p) = 1$.
* `Papers.arxiv_2309_05917.psiTilde_eq_of_rat_eq`: well-definedness of $\widetilde{\psi}(m, n)$
  (`main.tex:131`).
* `Papers.arxiv_2309_05917.psiPoly_comp` and `Papers.arxiv_2309_05917.psi_eval`:
  $\psi(A \circ B) = \psi(A) \circ \psi(B)$ and $\psi(A(b)) = \psi(A)(\psi(b))$
  (`main.tex:139-141`).
* `Papers.arxiv_2309_05917.polyIfsEval_conj`: conjugation invariance
  $\Phi_{V \circ P \circ U, w} = V \circ \Phi_{P, w} \circ U$.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2309_05917

section ResidueSections

/-- Canonical residue section $\mathrm{rem}_p : \mathbb{F}_p \to \mathbb{Z}$ returning the unique
integer $m \in \{0, 1, \dots, p - 1\}$ with $\varphi(m) = \alpha$ (`main.tex:123`). -/
def remP (p : ℕ) (x : ZMod p) : ℤ :=
  (x.val : ℤ)

/-- Nonnegativity of `remP`. -/
theorem remP_nonneg (p : ℕ) (x : ZMod p) : 0 ≤ remP p x :=
  Int.natCast_nonneg x.val

/-- Upper bound `remP p x < p` for `p ≠ 0`. -/
theorem remP_lt {p : ℕ} [NeZero p] (x : ZMod p) : remP p x < p :=
  Int.ofNat_lt.mpr (ZMod.val_lt x)

/-- `remP p` is a right inverse (section) of the canonical projection $\varphi : \mathbb{Z} \to
\mathbb{F}_p$. -/
theorem intCast_remP {p : ℕ} [NeZero p] (x : ZMod p) : ((remP p x : ℤ) : ZMod p) = x := by
  simp only [remP, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- On integers `0 ≤ m < p`, `remP p` recovers `m` from its residue class `(m : ZMod p)`. -/
theorem remP_intCast {p : ℕ} {m : ℤ} (hm0 : 0 ≤ m) (hmp : m < p) :
    remP p (m : ZMod p) = m := by
  have hcast : (m : ZMod p) = ((m.toNat : ℕ) : ZMod p) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0]
  have hlt : m.toNat < p := by omega
  rw [remP, hcast, ZMod.val_natCast_of_lt hlt, Int.toNat_of_nonneg hm0]

/-- Centered residue operator `a mods p` (`main.tex:309`) returning the integer representative in
$(-p/2, p/2]$ (and strictly $(-p/2, p/2)$ when $p$ is odd). -/
def modsP (p : ℕ) (x : ZMod p) : ℤ :=
  if 2 * x.val < p then (x.val : ℤ) else (x.val : ℤ) - (p : ℤ)

/-- `modsP p` is a section of the canonical projection $\mathbb{Z} \to \mathbb{F}_p$. -/
theorem intCast_modsP {p : ℕ} [NeZero p] (x : ZMod p) : ((modsP p x : ℤ) : ZMod p) = x := by
  unfold modsP
  split_ifs
  · simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  · simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self, sub_zero]

/-- For odd $p$, `modsP p x` satisfies $2 \lvert \mathrm{mods}_p(x) \rvert < p$, i.e.,
$\lvert \mathrm{mods}_p(x) \rvert < p / 2$. -/
theorem two_mul_abs_modsP_lt {p : ℕ} (hp : Odd p) (x : ZMod p) :
    2 * |modsP p x| < (p : ℤ) := by
  have : NeZero p := ⟨by rcases hp with ⟨k, rfl⟩; omega⟩
  have hxlt : x.val < p := ZMod.val_lt x
  unfold modsP
  split_ifs with h
  · rw [abs_of_nonneg (Int.natCast_nonneg _)]
    omega
  · have hne : 2 * x.val ≠ p := by
      rcases hp with ⟨k, rfl⟩
      omega
    have hgt : p < 2 * x.val := by omega
    rw [abs_of_neg (by omega)]
    omega

/-- On integers `m` with $2 |m| < p$, `modsP p` recovers `m` from `(m : ZMod p)`. -/
theorem modsP_intCast {p : ℕ} {m : ℤ} (hm : 2 * |m| < (p : ℤ)) :
    modsP p (m : ZMod p) = m := by
  by_cases hm0 : 0 ≤ m
  · have hlt : m < p := by
      have : |m| = m := abs_of_nonneg hm0
      omega
    have hval : (m : ZMod p).val = m.toNat := by
      have hcast : (m : ZMod p) = ((m.toNat : ℕ) : ZMod p) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0]
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
    unfold modsP
    have hcond : 2 * m.toNat < p := by
      have : |m| = m := abs_of_nonneg hm0
      omega
    simp only [hval, hcond, ↓reduceIte, Int.toNat_of_nonneg hm0]
  · push Not at hm0
    have habs : |m| = -m := abs_of_neg hm0
    have hpos : 0 ≤ m + p := by omega
    have hlt : m + p < p := by omega
    have hcast : (m : ZMod p) = (((m + p).toNat : ℕ) : ZMod p) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos, Int.cast_add, Int.cast_natCast,
        ZMod.natCast_self, add_zero]
    have hval : (m : ZMod p).val = (m + p).toNat := by
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
    unfold modsP
    have hcond : ¬ (2 * (m + p).toNat < p) := by omega
    simp only [hval, hcond, ↓reduceIte, Int.toNat_of_nonneg hpos]
    omega

end ResidueSections

section LocalSubring

/-- Equation (`\ref{ring}`, `main.tex:127`): the subring
$\mathcal{R}_p = \{ r \in \mathbb{Q} : \exists m \in \mathbb{Z}, \exists n \ge 1, (n, p) = 1
\land r = m / n \}$ of $\mathbb{Q}$. -/
def localSubring (p : ℕ) : Subring ℚ where
  carrier := { r : ℚ | ∃ (m : ℤ) (n : ℕ), 1 ≤ n ∧ Nat.Coprime n p ∧ r = (m : ℚ) / (n : ℚ) }
  mul_mem' := by
    rintro a b ⟨m₁, n₁, hn₁, hc₁, rfl⟩ ⟨m₂, n₂, hn₂, hc₂, rfl⟩
    refine ⟨m₁ * m₂, n₁ * n₂, Nat.mul_pos hn₁ hn₂, hc₁.mul_left hc₂, ?_⟩
    push_cast
    ring
  one_mem' := ⟨1, 1, le_refl 1, Nat.coprime_one_left p, by norm_num⟩
  add_mem' := by
    rintro a b ⟨m₁, n₁, hn₁, hc₁, rfl⟩ ⟨m₂, n₂, hn₂, hc₂, rfl⟩
    refine ⟨m₁ * (n₂ : ℤ) + m₂ * (n₁ : ℤ), n₁ * n₂, Nat.mul_pos hn₁ hn₂, hc₁.mul_left hc₂, ?_⟩
    have hn₁' : (n₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn₂' : (n₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
  zero_mem' := ⟨0, 1, le_refl 1, Nat.coprime_one_left p, by norm_num⟩
  neg_mem' := by
    rintro a ⟨m, n, hn, hc, rfl⟩
    refine ⟨-m, n, hn, hc, ?_⟩
    push_cast
    ring

/-- Lowest-terms characterization of $\mathcal{R}_p$: a rational $r \in \mathbb{Q}$ belongs to
`localSubring p` if and only if its reduced denominator `r.den` is coprime to $p$. -/
theorem mem_localSubring_iff_coprime_den (p : ℕ) (r : ℚ) :
    r ∈ localSubring p ↔ Nat.Coprime r.den p := by
  constructor
  · rintro ⟨m, n, hn, hcop, hreq⟩
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hq : (r.num : ℚ) * (n : ℚ) = (m : ℚ) * (r.den : ℚ) := by
      have h1 : (r.num : ℚ) / (r.den : ℚ) = (m : ℚ) / (n : ℚ) := by
        rw [Rat.num_div_den, hreq]
      field_simp at h1
      linarith
    have hz : r.num * (n : ℤ) = m * (r.den : ℤ) := by
      exact_mod_cast hq
    have hdvd_int : (r.den : ℤ) ∣ r.num * (n : ℤ) := ⟨m, by linarith⟩
    have hdvd_nat : r.den ∣ r.num.natAbs * n := by
      have h := Int.natAbs_dvd_natAbs.mpr hdvd_int
      simpa [Int.natAbs_mul] using h
    have hdvd_n : r.den ∣ n := (r.reduced.symm).dvd_of_dvd_mul_left hdvd_nat
    exact hcop.coprime_dvd_left hdvd_n
  · intro hcop
    exact ⟨r.num, r.den, r.pos, hcop, r.num_div_den.symm⟩

/-- Every integer belongs to $\mathcal{R}_p$. -/
theorem intCast_mem_localSubring (p : ℕ) (m : ℤ) : (m : ℚ) ∈ localSubring p :=
  ⟨m, 1, le_refl 1, Nat.coprime_one_left p, by simp⟩

/-- Any fraction $m / n$ with $n \ge 1$ and $\gcd(n, p) = 1$ belongs to $\mathcal{R}_p$. -/
theorem div_mem_localSubring {p : ℕ} {m : ℤ} {n : ℕ} (hn : 1 ≤ n) (hcop : Nat.Coprime n p) :
    (m : ℚ) / (n : ℚ) ∈ localSubring p :=
  ⟨m, n, hn, hcop, rfl⟩

/-- Auxiliary fraction reduction $\widetilde{\psi}(m, n) = \varphi(m)\varphi(n)^{-1}$
(`main.tex:130`). -/
def psiTilde (p : ℕ) (m : ℤ) (n : ℕ) : ZMod p :=
  (m : ZMod p) * ((n : ZMod p))⁻¹

private theorem natCast_ne_zero_of_coprime {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p) :
    (n : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp h
  have h1 : p ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hdvd (dvd_refl p)
  exact (Fact.out : p.Prime).not_dvd_one h1

/-- Well-definedness of $\widetilde{\psi}$ (`main.tex:131`): if $m / n = m' / n'$ in $\mathbb{Q}$
with $n, n' \ge 1$ coprime to a prime $p$, then $\widetilde{\psi}(m, n) = \widetilde{\psi}(m', n')$.
-/
theorem psiTilde_eq_of_rat_eq {p : ℕ} [Fact p.Prime] {m m' : ℤ} {n n' : ℕ}
    (hn : 1 ≤ n) (hn' : 1 ≤ n') (hcn : Nat.Coprime n p) (hcn' : Nat.Coprime n' p)
    (heq : (m : ℚ) / (n : ℚ) = (m' : ℚ) / (n' : ℚ)) :
    psiTilde p m n = psiTilde p m' n' := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn'0 : (n' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq : (m : ℚ) * (n' : ℚ) = (m' : ℚ) * (n : ℚ) := by
    field_simp at heq
    linarith
  have hz : m * (n' : ℤ) = m' * (n : ℤ) := by exact_mod_cast hq
  have hmod : (m : ZMod p) * (n' : ZMod p) = (m' : ZMod p) * (n : ZMod p) := by
    have := congrArg (Int.cast : ℤ → ZMod p) hz
    simpa only [Int.cast_mul, Int.cast_natCast] using this
  have hnz : (n : ZMod p) ≠ 0 := natCast_ne_zero_of_coprime hcn
  have hn'z : (n' : ZMod p) ≠ 0 := natCast_ne_zero_of_coprime hcn'
  simp only [psiTilde]
  calc
    (m : ZMod p) * (n : ZMod p)⁻¹
        = (m : ZMod p) * (n' : ZMod p) * (n' : ZMod p)⁻¹ * (n : ZMod p)⁻¹ := by
          rw [mul_assoc (m : ZMod p), mul_inv_cancel₀ hn'z, mul_one]
    _ = (m' : ZMod p) * (n : ZMod p) * (n' : ZMod p)⁻¹ * (n : ZMod p)⁻¹ := by rw [hmod]
    _ = (m' : ZMod p) * (n' : ZMod p)⁻¹ := by
          field_simp

private def psiFun (p : ℕ) (r : localSubring p) : ZMod p :=
  psiTilde p (r : ℚ).num (r : ℚ).den

private theorem psiFun_eq_psiTilde {p : ℕ} [Fact p.Prime] (r : localSubring p)
    {m : ℤ} {n : ℕ} (hn : 1 ≤ n) (hcop : Nat.Coprime n p) (heq : (r : ℚ) = (m : ℚ) / (n : ℚ)) :
    psiFun p r = psiTilde p m n := by
  have hcr : Nat.Coprime (r : ℚ).den p := (mem_localSubring_iff_coprime_den p r).mp r.2
  exact psiTilde_eq_of_rat_eq (r : ℚ).pos hn hcr hcop ((r : ℚ).num_div_den.trans heq)

/-- The canonical ring homomorphism $\psi : \mathcal{R}_p \to+* \mathbb{F}_p$ extending
$\varphi : \mathbb{Z} \to \mathbb{F}_p$ (`main.tex:134-135`). -/
def psi (p : ℕ) [Fact p.Prime] : localSubring p →+* ZMod p where
  toFun := psiFun p
  map_one' := by
    have h := psiFun_eq_psiTilde (p := p) 1 (m := 1) (n := 1) (le_refl 1) (Nat.coprime_one_left p)
      (by norm_num)
    simpa [psiTilde] using h
  map_mul' x y := by
    have hx := (mem_localSubring_iff_coprime_den p x).mp x.2
    have hy := (mem_localSubring_iff_coprime_den p y).mp y.2
    have hxy : ((x * y : localSubring p) : ℚ) =
        (((x : ℚ).num * (y : ℚ).num : ℤ) : ℚ) / (((x : ℚ).den * (y : ℚ).den : ℕ) : ℚ) := by
      push_cast
      conv_lhs => rw [← Rat.num_div_den (x : ℚ), ← Rat.num_div_den (y : ℚ)]
      ring
    rw [psiFun_eq_psiTilde (x * y) (Nat.mul_pos (x : ℚ).pos (y : ℚ).pos) (hx.mul_left hy) hxy]
    simp only [psiFun, psiTilde, Int.cast_mul, Nat.cast_mul, mul_inv]
    ring
  map_zero' := by
    have h := psiFun_eq_psiTilde (p := p) 0 (m := 0) (n := 1) (le_refl 1) (Nat.coprime_one_left p)
      (by norm_num)
    simpa [psiTilde] using h
  map_add' x y := by
    have hx := (mem_localSubring_iff_coprime_den p x).mp x.2
    have hy := (mem_localSubring_iff_coprime_den p y).mp y.2
    have hdx0 : ((x : ℚ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x : ℚ).den_nz
    have hdy0 : ((y : ℚ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (y : ℚ).den_nz
    have hxy : ((x + y : localSubring p) : ℚ) =
        (((x : ℚ).num * ((y : ℚ).den : ℤ) + (y : ℚ).num * ((x : ℚ).den : ℤ) : ℤ) : ℚ) /
          (((x : ℚ).den * (y : ℚ).den : ℕ) : ℚ) := by
      push_cast
      conv_lhs => rw [← Rat.num_div_den (x : ℚ), ← Rat.num_div_den (y : ℚ)]
      field_simp
    rw [psiFun_eq_psiTilde (x + y) (Nat.mul_pos (x : ℚ).pos (y : ℚ).pos) (hx.mul_left hy) hxy]
    have hdxz : ((x : ℚ).den : ZMod p) ≠ 0 := natCast_ne_zero_of_coprime hx
    have hdyz : ((y : ℚ).den : ZMod p) ≠ 0 := natCast_ne_zero_of_coprime hy
    simp only [psiFun, psiTilde, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    field_simp

/-- Formula for $\psi$ on any fraction representation $r = m / n \in \mathcal{R}_p$ with
$(n, p) = 1$. -/
theorem psi_eq_div {p : ℕ} [Fact p.Prime] (r : localSubring p) {m : ℤ} {n : ℕ}
    (hn : 1 ≤ n) (hcop : Nat.Coprime n p) (heq : (r : ℚ) = (m : ℚ) / (n : ℚ)) :
    psi p r = (m : ZMod p) * ((n : ZMod p))⁻¹ :=
  psiFun_eq_psiTilde r hn hcop heq

/-- $\psi$ extends the canonical integer projection $\varphi : \mathbb{Z} \to \mathbb{F}_p$
(`main.tex:135`). -/
theorem psi_intCast {p : ℕ} [Fact p.Prime] (m : ℤ) :
    psi p ⟨(m : ℚ), intCast_mem_localSubring p m⟩ = (m : ZMod p) := by
  have h := psi_eq_div (p := p) ⟨(m : ℚ), intCast_mem_localSubring p m⟩
    (m := m) (n := 1) (le_refl 1) (Nat.coprime_one_left p) (by simp)
  simpa using h

/-- Polynomial extension $\psi : \mathcal{R}_p[x] \to+* \mathbb{F}_p[x]$ (`main.tex:137`). -/
noncomputable def psiPoly (p : ℕ) [Fact p.Prime] : (localSubring p)[X] →+* (ZMod p)[X] :=
  Polynomial.mapRingHom (psi p)

/-- Action of `psiPoly` on constant polynomials. -/
@[simp]
theorem psiPoly_C {p : ℕ} [Fact p.Prime] (c : localSubring p) :
    psiPoly p (Polynomial.C c) = Polynomial.C (psi p c) := by
  simp only [psiPoly, Polynomial.coe_mapRingHom, Polynomial.map_C]

/-- Action of `psiPoly` on the indeterminate `Polynomial.X`. -/
@[simp]
theorem psiPoly_X {p : ℕ} [Fact p.Prime] :
    psiPoly p Polynomial.X = Polynomial.X := by
  simp only [psiPoly, Polynomial.coe_mapRingHom, Polynomial.map_X]

/-- Composition compatibility $\psi(A \circ B) = \psi(A) \circ \psi(B)$ (`main.tex:139`). -/
theorem psiPoly_comp {p : ℕ} [Fact p.Prime] (A B : (localSubring p)[X]) :
    psiPoly p (A.comp B) = (psiPoly p A).comp (psiPoly p B) := by
  simp only [psiPoly, Polynomial.coe_mapRingHom, Polynomial.map_comp]

/-- Evaluation compatibility $\psi(A(b)) = \psi(A)(\psi(b))$ (`main.tex:141`). -/
theorem psi_eval {p : ℕ} [Fact p.Prime] (A : (localSubring p)[X]) (b : localSubring p) :
    psi p (A.eval b) = (psiPoly p A).eval (psi p b) := by
  simp only [psiPoly, Polynomial.coe_mapRingHom, Polynomial.eval_map_apply]

end LocalSubring

section PolynomialIFS

variable {R S : Type*} [CommSemiring R] [CommSemiring S] {ν : ℕ}

/-- Iterated composition $\Phi_{P, w} = P_{w_1} \circ P_{w_2} \circ \cdots \circ P_{w_n}$ of
univariate polynomials over a semiring `R`. -/
noncomputable def polyIfsEval (P : Fin ν → R[X]) : List (Fin ν) → R[X]
  | [] => Polynomial.X
  | a :: w => (P a).comp (polyIfsEval P w)

@[simp]
theorem polyIfsEval_nil (P : Fin ν → R[X]) : polyIfsEval P [] = Polynomial.X := by rfl

@[simp]
theorem polyIfsEval_cons (P : Fin ν → R[X]) (a : Fin ν) (w : List (Fin ν)) :
    polyIfsEval P (a :: w) = (P a).comp (polyIfsEval P w) := by rfl

/-- Concatenation law $\Phi_{P, u \cdot v} = \Phi_{P, u} \circ \Phi_{P, v}$ for polynomial IFS. -/
theorem polyIfsEval_append (P : Fin ν → R[X]) (u v : List (Fin ν)) :
    polyIfsEval P (u ++ v) = (polyIfsEval P u).comp (polyIfsEval P v) := by
  induction u with
  | nil => simp [Polynomial.X_comp]
  | cons a u ih =>
    simp only [List.cons_append, polyIfsEval_cons, ih, Polynomial.comp_assoc]

/-- Evaluation of `polyIfsEval` coincides with `ifsEval` of the induced polynomial functions. -/
theorem eval_polyIfsEval (P : Fin ν → R[X]) (w : List (Fin ν)) (x : R) :
    (polyIfsEval P w).eval x = ifsEval (fun j t ↦ (P j).eval t) w x := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [polyIfsEval_cons, Polynomial.eval_comp, ih, ifsEval_cons]

/-- Mapping polynomial coefficients along a ring homomorphism commutes with `polyIfsEval`. -/
theorem map_polyIfsEval (φ : R →+* S) (P : Fin ν → R[X]) (w : List (Fin ν)) :
    (polyIfsEval P w).map φ = polyIfsEval (fun j ↦ (P j).map φ) w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [polyIfsEval_cons, Polynomial.map_comp, ih]

/-- Conjugation law for polynomial IFS: if $U \circ V = X$ and $V \circ U = X$, then
$\Phi_{V \circ P \circ U, w} = V \circ \Phi_{P, w} \circ U$. -/
theorem polyIfsEval_conj (P : Fin ν → R[X]) {U V : R[X]}
    (hUV : U.comp V = Polynomial.X) (hVU : V.comp U = Polynomial.X) (w : List (Fin ν)) :
    polyIfsEval (fun j ↦ V.comp ((P j).comp U)) w = V.comp ((polyIfsEval P w).comp U) := by
  induction w with
  | nil =>
    simp only [polyIfsEval_nil, Polynomial.X_comp, hVU]
  | cons a w ih =>
    simp only [polyIfsEval_cons, ih]
    rw [Polynomial.comp_assoc, Polynomial.comp_assoc, ← Polynomial.comp_assoc U V, hUV,
      Polynomial.X_comp, ← Polynomial.comp_assoc (P a)]

/-- `psiPoly` commutes with `polyIfsEval`. -/
theorem psiPoly_polyIfsEval {p ν : ℕ} [Fact p.Prime] (P : Fin ν → (localSubring p)[X])
    (w : List (Fin ν)) :
    psiPoly p (polyIfsEval P w) = polyIfsEval (fun j ↦ psiPoly p (P j)) w := by
  induction w with
  | nil => simp only [polyIfsEval_nil, psiPoly_X]
  | cons a u ih => simp only [polyIfsEval_cons, psiPoly_comp, ih]

end PolynomialIFS

end Papers.arxiv_2309_05917
