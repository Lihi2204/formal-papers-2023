module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praveen Kumar, Sudhan Majhi, Subhabrata
   Paul, "A Direct Construction of Optimal Symmetrical Z-Complementary Code Sets of Prime Power
   Lengths", arXiv:2305.01442 (v1), https://arxiv.org/abs/2305.01442v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01442.DigitShifts
public import Papers.arxiv_2305_01442.Preliminaries

/-!
# MVF-Based Prime-Power Optimal SZCCS Construction and Cancellation Lemmas

This module defines the multivariable function $g : \{0, \dots, p-1\}^m \to \mathbb{Z}_q$ and
the code set $A = \{A^0, \dots, A^{p^{k+\delta}-1}\}$ of Theorem 1 (`\label{thm5.1}`, Eqs. (4)–(17),
lines 257–343) of Kumar, Majhi, and Paul (`arXiv:2305.01442v1`, `accepted_isit_v1.tex`), and
proves:

1. **Path-partition structure (`PathPartition`)**: partitions $\{1, \dots, m - \delta\}$ into $k$
   nonempty ordered paths $S_\beta = \{\pi_\beta(1), \dots, \pi_\beta(m_\beta)\}$ with
   $1 \le k \le m - \delta$.
2. **Constructed MVFs and code set (`baseMVF`, `codeMVF`, `constructedCodeSet`)**:
   Equations (4) and (5) of Theorem 1.
3. **Case I (`caseI_pair_sum_eq_zero`, Eqs. (7)–(11) & (21))**: when $r_{\pi_\beta(1)} \neq
   s_{\pi_\beta(1)}$, pairing $\sigma$ with its cyclic shifts $\sigma^{(j)}$ at coordinate $\beta$
   annihilates the $p$-element character sum.
4. **Tail-digit contradiction (`exists_path_digit_ne_of_mem_symmZCZSet`, Eqs. (13)–(14))**: for
   $|\tau| \in (\mathcal{T}_1 \cup \mathcal{T}_2) \cap \mathcal{T}$ and $s = r + \tau$, not all
   digits in $\{1, \dots, m - \delta\}$ can agree between $r$ and $s$.
5. **Case II difference identities (`baseMVF_sub_shift_eq`, Eqs. (15)–(17))**: shifting coordinate
   $\pi_{\hat{\beta}}(\hat{\gamma} - 1)$ by $-j \pmod p$ produces the exact phase difference
   $(q / p) j (s_{\pi_{\hat{\beta}}(\hat{\gamma})} - r_{\pi_{\hat{\beta}}(\hat{\gamma})})$.

## Main declarations

* `Papers.arxiv_2305_01442.PathPartition`: ordered partition of $\{0, \dots, m - \delta - 1\}$
  into $k$ disjoint nonempty paths.
* `Papers.arxiv_2305_01442.baseMVF`, `Papers.arxiv_2305_01442.codeMVF`,
  `Papers.arxiv_2305_01442.constructedCodeSet`: Equations (4) and (5) of Theorem 1.
* `Papers.arxiv_2305_01442.caseI_pair_sum_eq_zero`,
  `Papers.arxiv_2305_01442.caseI_total_sum_eq_zero`: Case I cancellation (Eqs. (7)–(11), (21)).
* `Papers.arxiv_2305_01442.exists_path_digit_ne_of_mem_symmZCZSet`: Case II pivot existence
  (Eqs. (13)–(14)).
* `Papers.arxiv_2305_01442.baseMVF_sub_shift_eq`,
  `Papers.arxiv_2305_01442.caseII_pair_sum_eq_zero`: Case II difference formulas and
  cancellation (Eqs. (15)–(19), (23)).

## Source correspondence

* `accepted_isit_v1.tex` (`arXiv:2305.01442v1`):
  - Theorem 1 construction (`\label{thm5.1}`, Eqs. (4)–(5), lines 257–270): `PathPartition`,
    `baseMVF`, `codeMVF`, `constructedCodeSet`.
  - Proof Case I (Eqs. (7)–(11), (21), lines 284–309, 351–358): `caseI_pair_sum_eq_zero`,
    `caseI_total_sum_eq_zero`.
  - Proof Case II (Eqs. (13)–(19), (23), lines 310–342, 359–362):
    `exists_path_digit_ne_of_mem_symmZCZSet`, `baseMVF_sub_shift_eq`, `caseII_pair_sum_eq_zero`.

## Formalization Notes

* In Theorem 1 (`\label{thm5.1}`, line 260), the quadratic sum $\sum_{\gamma=1}^{m_\beta - 1}
  x_{\pi_\beta(\gamma)} x_{\pi_\beta(\gamma+1)}$ implicitly requires $m_\beta \ge 1$ (nonempty
  blocks $S_\beta$) so that the path endpoints $\pi_\beta(1)$ and $\pi_\beta(m_\beta)$ exist;
  `PathPartition` records $0 < \mathrm{len}\,\beta$ explicitly.
* In Equation (17) (line 330), the paper writes $r_{\pi_{\hat{\beta}}(\hat{\gamma}-2)} \neq
  s_{\pi_{\hat{\beta}}(\hat{\gamma}-2)}$ as a typo for $r_{\pi_{\hat{\beta}}(\hat{\gamma})} \neq
  s_{\pi_{\hat{\beta}}(\hat{\gamma})}$ (note that $\hat{\gamma} \ge 2$ since
  $r_{\pi_{\hat{\beta}}(1)} = s_{\pi_{\hat{\beta}}(1)}$, and when $\hat{\gamma} = 2$ there is
  no $\hat{\gamma} - 2$ term, while for $\hat{\gamma} > 2$ minimality of $\hat{\gamma}$ actually
  gives $r_{\pi_{\hat{\beta}}(\hat{\gamma}-2)} = s_{\pi_{\hat{\beta}}(\hat{\gamma}-2)}$).
  `baseMVF_sub_shift_eq` and `caseII_pair_sum_eq_zero` handle both $\hat{\gamma} = 1$ (0-indexed)
  and $\hat{\gamma} > 1$ cleanly without relying on $\hat{\gamma} - 2$.
-/

public section

open PaperLib
open scoped BigOperators

namespace Papers.arxiv_2305_01442

/-! ### Path Partition of `{0, ..., m - δ - 1}` -/

section PathPartitionDef

/-- **Theorem 1 (`thm5.1`) path partition**: a partition of `{0, ..., m - δ - 1}` into `k`
disjoint nonempty ordered paths `π β : Fin (len β) ↪ Fin (m - δ)`. -/
@[ext]
structure PathPartition (m δ k : ℕ) where
  /-- Length $m_\beta \ge 1$ of the $\beta$-th path $S_\beta$. -/
  len : Fin k → ℕ
  /-- Every path $S_\beta$ is nonempty ($m_\beta \ge 1$). -/
  len_pos : ∀ β : Fin k, 0 < len β
  /-- Ordering map $\pi_\beta : \{1, \dots, m_\beta\} \to \{1, \dots, m - \delta\}$ (0-indexed). -/
  π : (β : Fin k) → Fin (len β) ↪ Fin (m - δ)
  /-- Disjointness of distinct blocks $S_{\beta_1} \cap S_{\beta_2} = \emptyset$. -/
  disjoint : ∀ {β₁ β₂ : Fin k}, β₁ ≠ β₂ →
    ∀ (γ₁ : Fin (len β₁)) (γ₂ : Fin (len β₂)), π β₁ γ₁ ≠ π β₂ γ₂
  /-- Coverage $\bigcup_{\beta = 1}^k S_\beta = \{1, \dots, m - \delta\}$. -/
  cover : ∀ i : Fin (m - δ), ∃ (β : Fin k) (γ : Fin (len β)), π β γ = i

/-- Embed a path element `π β γ : Fin (m - δ)` into `Fin m`. -/
def PathPartition.embed {m δ k : ℕ} (P : PathPartition m δ k) (β : Fin k)
    (γ : Fin (P.len β)) : Fin m :=
  ⟨(P.π β γ).1, Nat.lt_of_lt_of_le (P.π β γ).2 (Nat.sub_le m δ)⟩

/-- Definitional formula for `PathPartition.embed`. -/
theorem PathPartition.embed_def {m δ k : ℕ} (P : PathPartition m δ k) (β : Fin k)
    (γ : Fin (P.len β)) :
    P.embed β γ = ⟨(P.π β γ).1, Nat.lt_of_lt_of_le (P.π β γ).2 (Nat.sub_le m δ)⟩ := by
  rfl

/-- `PathPartition.embed` is jointly injective in `(β, γ)`. -/
theorem PathPartition.embed_injective {m δ k : ℕ} (P : PathPartition m δ k)
    {β₁ β₂ : Fin k} {γ₁ : Fin (P.len β₁)} {γ₂ : Fin (P.len β₂)}
    (h : P.embed β₁ γ₁ = P.embed β₂ γ₂) :
    ∃ hβ : β₁ = β₂, hβ ▸ γ₁ = γ₂ := by
  have hπ : P.π β₁ γ₁ = P.π β₂ γ₂ := Fin.ext (congrArg (Fin.val (n := m)) h)
  rcases eq_or_ne β₁ β₂ with rfl | hne
  · exact ⟨rfl, (P.π β₁).injective hπ⟩
  · exact absurd hπ (P.disjoint hne γ₁ γ₂)

/-- `PathPartition.embed β γ` lies strictly below `m - δ`. -/
theorem PathPartition.embed_val_lt {m δ k : ℕ} (P : PathPartition m δ k) (β : Fin k)
    (γ : Fin (P.len β)) :
    (P.embed β γ).1 < m - δ :=
  (P.π β γ).2

/-- First element $\pi_\beta(1)$ (0-indexed `0`) of path $\beta$. -/
def PathPartition.first {m δ k : ℕ} (P : PathPartition m δ k) (β : Fin k) : Fin m :=
  P.embed β ⟨0, P.len_pos β⟩

/-- Definitional formula for `PathPartition.first`. -/
theorem PathPartition.first_def {m δ k : ℕ} (P : PathPartition m δ k) (β : Fin k) :
    P.first β = P.embed β ⟨0, P.len_pos β⟩ := by
  rfl

/-- Last element $\pi_\beta(m_\beta)$ (0-indexed `len β - 1`) of path $\beta$. -/
def PathPartition.last {m δ k : ℕ} (P : PathPartition m δ k) (β : Fin k) : Fin m :=
  P.embed β ⟨P.len β - 1, Nat.sub_lt (P.len_pos β) Nat.one_pos⟩

/-- Definitional formula for `PathPartition.last`. -/
theorem PathPartition.last_def {m δ k : ℕ} (P : PathPartition m δ k) (β : Fin k) :
    P.last β = P.embed β ⟨P.len β - 1, Nat.sub_lt (P.len_pos β) Nat.one_pos⟩ := by
  rfl

/-- `PathPartition.first` is injective across paths $\beta \in \{0, \dots, k - 1\}$. -/
theorem PathPartition.first_injective {m δ k : ℕ} (P : PathPartition m δ k) :
    Function.Injective P.first := by
  intro β₁ β₂ h
  exact (P.embed_injective h).1

/-- `PathPartition.last` is injective across paths $\beta \in \{0, \dots, k - 1\}$. -/
theorem PathPartition.last_injective {m δ k : ℕ} (P : PathPartition m δ k) :
    Function.Injective P.last := by
  intro β₁ β₂ h
  exact (P.embed_injective h).1

/-- Tail coordinate $m - \delta + \beta$ (0-indexed) in `Fin m` for `β : Fin δ` and `δ ≤ m`. -/
def tailCoord {m δ : ℕ} (hδm : δ ≤ m) (β : Fin δ) : Fin m :=
  ⟨m - δ + β.1, by omega⟩

/-- Definitional formula for `tailCoord`. -/
theorem tailCoord_def {m δ : ℕ} (hδm : δ ≤ m) (β : Fin δ) :
    tailCoord hδm β = ⟨m - δ + β.1, by omega⟩ := by
  rfl

/-- `tailCoord hδm` is injective. -/
theorem tailCoord_injective {m δ : ℕ} (hδm : δ ≤ m) :
    Function.Injective (tailCoord hδm) := by
  intro β₁ β₂ h
  have hv := congrArg Fin.val h
  dsimp only [tailCoord] at hv
  exact Fin.ext (by omega)

/-- Path last endpoints and tail coordinates are disjoint (`P.last β₁ ≠ tailCoord hδm β₂`). -/
theorem PathPartition.last_ne_tailCoord {m δ k : ℕ} (P : PathPartition m δ k) (hδm : δ ≤ m)
    (β₁ : Fin k) (β₂ : Fin δ) :
    P.last β₁ ≠ tailCoord hδm β₂ := by
  intro h
  have hv := congrArg Fin.val h
  have hlt := P.embed_val_lt β₁ ⟨P.len β₁ - 1, Nat.sub_lt (P.len_pos β₁) Nat.one_pos⟩
  dsimp only [PathPartition.last, tailCoord] at hv
  omega

end PathPartitionDef

/-! ### Equations (4) and (5): Base MVF, Code MVF, and Constructed Code Set -/

section ConstructionDefs

/-- **Equation (4) (`eqn5.4`)**: Base multivariable function
$g(x_1, \dots, x_m) = \frac{q}{p} \sum_{\beta=1}^k \sum_{\gamma=1}^{m_\beta - 1}
x_{\pi_\beta(\gamma)} x_{\pi_\beta(\gamma+1)} + \sum_{l=1}^m \lambda_l x_l + \lambda_0$. -/
def baseMVF {p q m δ k : ℕ} (P : PathPartition m δ k) (lam : Fin m → ZMod q)
    (lam0 : ZMod q) (x : Fin m → Fin p) : ZMod q :=
  ((q / p : ℕ) : ZMod q) *
      (∑ β : Fin k, ∑ γ : Fin (P.len β - 1),
        ((x (P.embed β ⟨γ.1, by omega⟩)).1 : ZMod q) *
          ((x (P.embed β ⟨γ.1 + 1, by omega⟩)).1 : ZMod q)) +
    (∑ l : Fin m, lam l * ((x l).1 : ZMod q)) + lam0

/-- Definitional formula for `baseMVF`. -/
theorem baseMVF_def {p q m δ k : ℕ} (P : PathPartition m δ k) (lam : Fin m → ZMod q)
    (lam0 : ZMod q) (x : Fin m → Fin p) :
    baseMVF P lam lam0 x =
      ((q / p : ℕ) : ZMod q) *
          (∑ β : Fin k, ∑ γ : Fin (P.len β - 1),
            ((x (P.embed β ⟨γ.1, by omega⟩)).1 : ZMod q) *
              ((x (P.embed β ⟨γ.1 + 1, by omega⟩)).1 : ZMod q)) +
        (∑ l : Fin m, lam l * ((x l).1 : ZMod q)) + lam0 := by
  rfl

/-- **Equation (5) (MVF form)**: Multivariable function $a^t_\sigma$ indexing row $\sigma \in
\{0, \dots, p^k - 1\}$ of code $A^t$ for $t \in \{0, \dots, p^{k+\delta} - 1\}$. -/
def codeMVF {p q m δ k : ℕ} (hp : 0 < p) (hδm : δ ≤ m) (P : PathPartition m δ k)
    (lam : Fin m → ZMod q) (lam0 : ZMod q) (t : Fin (p ^ (k + δ))) (σ : Fin (p ^ k))
    (x : Fin m → Fin p) : ZMod q :=
  baseMVF P lam lam0 x +
    ((q / p : ℕ) : ZMod q) *
      ((∑ β : Fin k,
          ((InformationTheory.littleEndianDigit p k hp σ β).1 : ZMod q) *
            ((x (P.first β)).1 : ZMod q)) +
       (∑ β : Fin k,
          ((InformationTheory.littleEndianDigit p (k + δ) hp t
              ⟨β.1, by omega⟩).1 : ZMod q) *
            ((x (P.last β)).1 : ZMod q)) +
       (∑ β : Fin δ,
          ((InformationTheory.littleEndianDigit p (k + δ) hp t
              ⟨k + β.1, by omega⟩).1 : ZMod q) *
            ((x (tailCoord hδm β)).1 : ZMod q)))

/-- Definitional formula for `codeMVF`. -/
theorem codeMVF_def {p q m δ k : ℕ} (hp : 0 < p) (hδm : δ ≤ m) (P : PathPartition m δ k)
    (lam : Fin m → ZMod q) (lam0 : ZMod q) (t : Fin (p ^ (k + δ))) (σ : Fin (p ^ k))
    (x : Fin m → Fin p) :
    codeMVF hp hδm P lam lam0 t σ x =
      baseMVF P lam lam0 x +
        ((q / p : ℕ) : ZMod q) *
          ((∑ β : Fin k,
              ((InformationTheory.littleEndianDigit p k hp σ β).1 : ZMod q) *
                ((x (P.first β)).1 : ZMod q)) +
           (∑ β : Fin k,
              ((InformationTheory.littleEndianDigit p (k + δ) hp t
                  ⟨β.1, by omega⟩).1 : ZMod q) *
                ((x (P.last β)).1 : ZMod q)) +
           (∑ β : Fin δ,
              ((InformationTheory.littleEndianDigit p (k + δ) hp t
                  ⟨k + β.1, by omega⟩).1 : ZMod q) *
                ((x (tailCoord hδm β)).1 : ZMod q))) := by
  rfl

/-- **Theorem 1 (`thm5.1`) constructed code set**
$A = \{A^0, A^1, \dots, A^{p^{k+\delta}-1}\}$ over $\mathbb{Z}_q$, where $A^t$ has rows
$\mathbf{a}^t_\sigma = \mathrm{mvfSeq}(a^t_\sigma)$ for $\sigma \in \{0, \dots, p^k - 1\}$. -/
def constructedCodeSet {p q m δ k : ℕ} (hp : 0 < p) (hδm : δ ≤ m) (P : PathPartition m δ k)
    (lam : Fin m → ZMod q) (lam0 : ZMod q) :
    Fin (p ^ (k + δ)) → Fin (p ^ k) → Fin (p ^ m) → ZMod q :=
  fun t σ ↦ mvfSeq p q m hp (codeMVF hp hδm P lam lam0 t σ)

/-- Definitional formula for `constructedCodeSet`. -/
theorem constructedCodeSet_def {p q m δ k : ℕ} (hp : 0 < p) (hδm : δ ≤ m)
    (P : PathPartition m δ k) (lam : Fin m → ZMod q) (lam0 : ZMod q) :
    constructedCodeSet hp hδm P lam lam0 =
      fun t σ ↦ mvfSeq p q m hp (codeMVF hp hδm P lam lam0 t σ) := by
  rfl

/-- Entrywise evaluation of `constructedCodeSet`. -/
@[simp, grind =]
theorem constructedCodeSet_apply {p q m δ k : ℕ} (hp : 0 < p) (hδm : δ ≤ m)
    (P : PathPartition m δ k) (lam : Fin m → ZMod q) (lam0 : ZMod q)
    (t : Fin (p ^ (k + δ))) (σ : Fin (p ^ k)) (r : Fin (p ^ m)) :
    constructedCodeSet hp hδm P lam lam0 t σ r =
      codeMVF hp hδm P lam lam0 t σ (InformationTheory.littleEndianDigit p m hp r) := by
  dsimp only [constructedCodeSet]
  rw [mvfSeq_apply]

end ConstructionDefs

/-! ### Case I: Head-Digit Difference and Row-Shift Cancellation (Eqs. (7)–(11), (21)) -/

section CaseI

/-- **Equations (7)–(8)**: Shifting the $\beta_0$-th digit of $\sigma \in \{0, \dots, p^k - 1\}$
by $j \in \mathbb{Z}_p$ changes $a^t_{\sigma, r}$ by
$(q / p) \cdot (j \cdot r_{\pi_{\beta_0}(1)} \bmod p)$. -/
theorem codeMVF_shift_row_sub {p q m δ k : ℕ} (hp : 0 < p) (hpq : p ∣ q) (hδm : δ ≤ m)
    (P : PathPartition m δ k) (lam : Fin m → ZMod q) (lam0 : ZMod q)
    (t : Fin (p ^ (k + δ))) (σ : Fin (p ^ k)) (β₀ : Fin k) (j : ZMod p)
    (x : Fin m → Fin p) :
    codeMVF hp hδm P lam lam0 t (shiftLittleEndianDigit p k hp σ β₀ j) x -
        codeMVF hp hδm P lam lam0 t σ x =
      ((q / p : ℕ) : ZMod q) *
        ((j * ((x (P.first β₀)).1 : ZMod p)).val : ZMod q) := by
  have : NeZero p := ⟨hp.ne'⟩
  rw [codeMVF_def, codeMVF_def]
  have hdiff :
      (baseMVF P lam lam0 x +
        ((q / p : ℕ) : ZMod q) *
          ((∑ β : Fin k,
              ((InformationTheory.littleEndianDigit p k hp
                (shiftLittleEndianDigit p k hp σ β₀ j) β).1 : ZMod q) *
                ((x (P.first β)).1 : ZMod q)) +
           (∑ β : Fin k,
              ((InformationTheory.littleEndianDigit p (k + δ) hp t ⟨β.1, by omega⟩).1 : ZMod q) *
                ((x (P.last β)).1 : ZMod q)) +
           (∑ β : Fin δ,
              ((InformationTheory.littleEndianDigit p (k + δ) hp t
                ⟨k + β.1, by omega⟩).1 : ZMod q) *
                ((x (tailCoord hδm β)).1 : ZMod q)))) -
      (baseMVF P lam lam0 x +
        ((q / p : ℕ) : ZMod q) *
          ((∑ β : Fin k,
              ((InformationTheory.littleEndianDigit p k hp σ β).1 : ZMod q) *
                ((x (P.first β)).1 : ZMod q)) +
           (∑ β : Fin k,
              ((InformationTheory.littleEndianDigit p (k + δ) hp t ⟨β.1, by omega⟩).1 : ZMod q) *
                ((x (P.last β)).1 : ZMod q)) +
           (∑ β : Fin δ,
              ((InformationTheory.littleEndianDigit p (k + δ) hp t
                ⟨k + β.1, by omega⟩).1 : ZMod q) *
                ((x (tailCoord hδm β)).1 : ZMod q)))) =
      ((q / p : ℕ) : ZMod q) *
        (((InformationTheory.littleEndianDigit p k hp
            (shiftLittleEndianDigit p k hp σ β₀ j) β₀).1 : ZMod q) -
          ((InformationTheory.littleEndianDigit p k hp σ β₀).1 : ZMod q)) *
          ((x (P.first β₀)).1 : ZMod q) := by
    have herase :
        (∑ β ∈ Finset.univ.erase β₀,
          ((InformationTheory.littleEndianDigit p k hp
            (shiftLittleEndianDigit p k hp σ β₀ j) β).1 : ZMod q) *
            ((x (P.first β)).1 : ZMod q)) =
        ∑ β ∈ Finset.univ.erase β₀,
          ((InformationTheory.littleEndianDigit p k hp σ β).1 : ZMod q) *
            ((x (P.first β)).1 : ZMod q) := by
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      rw [littleEndianDigit_shiftLittleEndianDigit_of_ne p k hp σ β₀ j
        (Finset.ne_of_mem_erase hβ)]
    have hsplit1 :
        (∑ β : Fin k,
          ((InformationTheory.littleEndianDigit p k hp
            (shiftLittleEndianDigit p k hp σ β₀ j) β).1 : ZMod q) *
            ((x (P.first β)).1 : ZMod q)) =
        ((InformationTheory.littleEndianDigit p k hp
            (shiftLittleEndianDigit p k hp σ β₀ j) β₀).1 : ZMod q) *
          ((x (P.first β₀)).1 : ZMod q) +
        ∑ β ∈ Finset.univ.erase β₀,
          ((InformationTheory.littleEndianDigit p k hp
            (shiftLittleEndianDigit p k hp σ β₀ j) β).1 : ZMod q) *
            ((x (P.first β)).1 : ZMod q) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ β₀)).symm
    have hsplit2 :
        (∑ β : Fin k,
          ((InformationTheory.littleEndianDigit p k hp σ β).1 : ZMod q) *
            ((x (P.first β)).1 : ZMod q)) =
        ((InformationTheory.littleEndianDigit p k hp σ β₀).1 : ZMod q) *
          ((x (P.first β₀)).1 : ZMod q) +
        ∑ β ∈ Finset.univ.erase β₀,
          ((InformationTheory.littleEndianDigit p k hp σ β).1 : ZMod q) *
            ((x (P.first β)).1 : ZMod q) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ β₀)).symm
    rw [hsplit1, hsplit2, herase]
    ring
  rw [hdiff]
  have hmod :
      (((InformationTheory.littleEndianDigit p k hp
          (shiftLittleEndianDigit p k hp σ β₀ j) β₀).1 : ZMod p) -
        ((InformationTheory.littleEndianDigit p k hp σ β₀).1 : ZMod p)) = j := by
    rw [natCast_littleEndianDigit_shiftLittleEndianDigit_self]
    ring
  have hsub := mul_div_mul_sub_eq hp hpq
    (InformationTheory.littleEndianDigit p k hp
      (shiftLittleEndianDigit p k hp σ β₀ j) β₀).1
    (InformationTheory.littleEndianDigit p k hp σ β₀).1 j hmod
  have hprod := mul_div_mul_natCast_eq hp hpq j.val (x (P.first β₀)).1
    (j * ((x (P.first β₀)).1 : ZMod p)) (by simp)
  calc ((q / p : ℕ) : ZMod q) *
        (((InformationTheory.littleEndianDigit p k hp
            (shiftLittleEndianDigit p k hp σ β₀ j) β₀).1 : ZMod q) -
          ((InformationTheory.littleEndianDigit p k hp σ β₀).1 : ZMod q)) *
          ((x (P.first β₀)).1 : ZMod q)
      = (((q / p : ℕ) : ZMod q) *
          (((InformationTheory.littleEndianDigit p k hp
              (shiftLittleEndianDigit p k hp σ β₀ j) β₀).1 : ZMod q) -
            ((InformationTheory.littleEndianDigit p k hp σ β₀).1 : ZMod q))) *
          ((x (P.first β₀)).1 : ZMod q) := by ring
    _ = (((q / p : ℕ) : ZMod q) * (j.val : ZMod q)) * ((x (P.first β₀)).1 : ZMod q) := by
          rw [hsub]
    _ = ((q / p : ℕ) : ZMod q) * ((j.val * (x (P.first β₀)).1 : ℕ) : ZMod q) := by
          push_cast; ring
    _ = ((q / p : ℕ) : ZMod q) *
          ((j * ((x (P.first β₀)).1 : ZMod p)).val : ZMod q) := hprod

/-- **Equations (9)–(11) and (21)**: When $r_{\pi_{\beta_0}(1)} \neq s_{\pi_{\beta_0}(1)}$,
summing $\omega_q^{a^{t_1}_{\sigma^{(j)}, r} - a^{t_2}_{\sigma^{(j)}, s}}$ over $j \in \mathbb{Z}_p$
vanishes identically for every $\sigma \in \{0, \dots, p^k - 1\}$. -/
theorem caseI_orbit_sum_eq_zero {p q m δ k : ℕ} [NeZero p] (hp : p.Prime) (hq : 0 < q) (hpq : p ∣ q)
    (hδm : δ ≤ m) (P : PathPartition m δ k) (lam : Fin m → ZMod q) (lam0 : ZMod q)
    (t₁ t₂ : Fin (p ^ (k + δ))) (σ : Fin (p ^ k)) {r s : Fin (p ^ m)} {β₀ : Fin k}
    (hne : InformationTheory.littleEndianDigit p m hp.pos r (P.first β₀) ≠
      InformationTheory.littleEndianDigit p m hp.pos s (P.first β₀)) :
    ∑ j : ZMod p,
      InformationTheory.rootOfUnity q hq
        (constructedCodeSet hp.pos hδm P lam lam0 t₁
            (shiftLittleEndianDigit p k hp.pos σ β₀ j) r -
          constructedCodeSet hp.pos hδm P lam lam0 t₂
            (shiftLittleEndianDigit p k hp.pos σ β₀ j) s) = 0 := by
  let c : ZMod p :=
    ((InformationTheory.littleEndianDigit p m hp.pos r (P.first β₀)).1 : ZMod p) -
      ((InformationTheory.littleEndianDigit p m hp.pos s (P.first β₀)).1 : ZMod p)
  have hc : c ≠ 0 := by
    intro hc0
    have heq_cast :
        ((InformationTheory.littleEndianDigit p m hp.pos r (P.first β₀)).1 : ZMod p) =
          ((InformationTheory.littleEndianDigit p m hp.pos s (P.first β₀)).1 : ZMod p) :=
      sub_eq_zero.mp hc0
    have heq_val := congrArg ZMod.val heq_cast
    rw [ZMod.val_natCast_of_lt (InformationTheory.littleEndianDigit p m hp.pos r _).2,
      ZMod.val_natCast_of_lt (InformationTheory.littleEndianDigit p m hp.pos s _).2] at heq_val
    exact hne (Fin.ext heq_val)
  have hterm : ∀ j : ZMod p,
      InformationTheory.rootOfUnity q hq
        (constructedCodeSet hp.pos hδm P lam lam0 t₁
            (shiftLittleEndianDigit p k hp.pos σ β₀ j) r -
          constructedCodeSet hp.pos hδm P lam lam0 t₂
            (shiftLittleEndianDigit p k hp.pos σ β₀ j) s) =
      InformationTheory.rootOfUnity q hq
        (constructedCodeSet hp.pos hδm P lam lam0 t₁ σ r -
          constructedCodeSet hp.pos hδm P lam lam0 t₂ σ s) *
      InformationTheory.rootOfUnity p hp.pos (c * j + 0) := fun j ↦ by
    have hr_sub := codeMVF_shift_row_sub hp.pos hpq hδm P lam lam0 t₁ σ β₀ j
      (InformationTheory.littleEndianDigit p m hp.pos r)
    have hs_sub := codeMVF_shift_row_sub hp.pos hpq hδm P lam lam0 t₂ σ β₀ j
      (InformationTheory.littleEndianDigit p m hp.pos s)
    let dr := InformationTheory.littleEndianDigit p m hp.pos r (P.first β₀)
    let ds := InformationTheory.littleEndianDigit p m hp.pos s (P.first β₀)
    have hdiff_mod :
        ((j * (dr.1 : ZMod p)).val : ZMod p) - ((j * (ds.1 : ZMod p)).val : ZMod p) =
          c * j + 0 := by
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      dsimp only [c, dr, ds]
      ring
    have hscale := mul_div_mul_sub_eq hp.pos hpq
      (j * (dr.1 : ZMod p)).val (j * (ds.1 : ZMod p)).val (c * j + 0) hdiff_mod
    have hexp :
        constructedCodeSet hp.pos hδm P lam lam0 t₁
            (shiftLittleEndianDigit p k hp.pos σ β₀ j) r -
          constructedCodeSet hp.pos hδm P lam lam0 t₂
            (shiftLittleEndianDigit p k hp.pos σ β₀ j) s =
        (constructedCodeSet hp.pos hδm P lam lam0 t₁ σ r -
          constructedCodeSet hp.pos hδm P lam lam0 t₂ σ s) +
        ((q / p : ℕ) : ZMod q) * ((c * j + 0).val : ZMod q) := by
      simp only [constructedCodeSet_apply]
      calc codeMVF hp.pos hδm P lam lam0 t₁
              (shiftLittleEndianDigit p k hp.pos σ β₀ j)
              (InformationTheory.littleEndianDigit p m hp.pos r) -
            codeMVF hp.pos hδm P lam lam0 t₂
              (shiftLittleEndianDigit p k hp.pos σ β₀ j)
              (InformationTheory.littleEndianDigit p m hp.pos s)
          = (codeMVF hp.pos hδm P lam lam0 t₁ σ
                (InformationTheory.littleEndianDigit p m hp.pos r) -
              codeMVF hp.pos hδm P lam lam0 t₂ σ
                (InformationTheory.littleEndianDigit p m hp.pos s)) +
            ((codeMVF hp.pos hδm P lam lam0 t₁
                (shiftLittleEndianDigit p k hp.pos σ β₀ j)
                (InformationTheory.littleEndianDigit p m hp.pos r) -
              codeMVF hp.pos hδm P lam lam0 t₁ σ
                (InformationTheory.littleEndianDigit p m hp.pos r)) -
             (codeMVF hp.pos hδm P lam lam0 t₂
                (shiftLittleEndianDigit p k hp.pos σ β₀ j)
                (InformationTheory.littleEndianDigit p m hp.pos s) -
              codeMVF hp.pos hδm P lam lam0 t₂ σ
                (InformationTheory.littleEndianDigit p m hp.pos s))) := by ring
        _ = (codeMVF hp.pos hδm P lam lam0 t₁ σ
                (InformationTheory.littleEndianDigit p m hp.pos r) -
              codeMVF hp.pos hδm P lam lam0 t₂ σ
                (InformationTheory.littleEndianDigit p m hp.pos s)) +
            (((q / p : ℕ) : ZMod q) * ((j * (dr.1 : ZMod p)).val : ZMod q) -
             ((q / p : ℕ) : ZMod q) * ((j * (ds.1 : ZMod p)).val : ZMod q)) := by
              rw [hr_sub, hs_sub]
        _ = (codeMVF hp.pos hδm P lam lam0 t₁ σ
                (InformationTheory.littleEndianDigit p m hp.pos r) -
              codeMVF hp.pos hδm P lam lam0 t₂ σ
                (InformationTheory.littleEndianDigit p m hp.pos s)) +
            ((q / p : ℕ) : ZMod q) * ((c * j + 0).val : ZMod q) := by
              rw [← mul_sub, hscale]
    rw [hexp, InformationTheory.rootOfUnity_add hq, rootOfUnity_mul_div_val hp.pos hq hpq]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_rootOfUnity_zmod_eq_zero_of_prime hp hc 0, mul_zero]

/-- **Case I total row sum (Eqs. (12), (22))**: Whenever $r_{\pi_{\beta_0}(1)} \neq
s_{\pi_{\beta_0}(1)}$ for some $\beta_0 \in \{0, \dots, k-1\}$, summing over all $\sigma \in
\{0, \dots, p^k - 1\}$ yields $0$. -/
theorem caseI_total_sum_eq_zero {p q m δ k : ℕ} [NeZero p] (hp : p.Prime) (hq : 0 < q) (hpq : p ∣ q)
    (hδm : δ ≤ m) (P : PathPartition m δ k) (lam : Fin m → ZMod q) (lam0 : ZMod q)
    (t₁ t₂ : Fin (p ^ (k + δ))) {r s : Fin (p ^ m)} {β₀ : Fin k}
    (hne : InformationTheory.littleEndianDigit p m hp.pos r (P.first β₀) ≠
      InformationTheory.littleEndianDigit p m hp.pos s (P.first β₀)) :
    ∑ σ : Fin (p ^ k),
      InformationTheory.rootOfUnity q hq
        (constructedCodeSet hp.pos hδm P lam lam0 t₁ σ r -
          constructedCodeSet hp.pos hδm P lam lam0 t₂ σ s) = 0 := by
  let F : Fin (p ^ k) → ℂ := fun σ ↦
    InformationTheory.rootOfUnity q hq
      (constructedCodeSet hp.pos hδm P lam lam0 t₁ σ r -
        constructedCodeSet hp.pos hδm P lam lam0 t₂ σ s)
  change ∑ σ : Fin (p ^ k), F σ = 0
  have hshift : ∀ j : ZMod p, ∑ σ : Fin (p ^ k), F σ =
      ∑ σ : Fin (p ^ k), F (shiftLittleEndianDigit p k hp.pos σ β₀ j) := fun j ↦
    (Fintype.sum_equiv (shiftLittleEndianDigitEquiv p k hp.pos β₀ j)
      (fun σ ↦ F (shiftLittleEndianDigit p k hp.pos σ β₀ j)) F
      (fun _ ↦ by simp only [shiftLittleEndianDigitEquiv_apply])).symm
  have hmul : (p : ℂ) * ∑ σ : Fin (p ^ k), F σ =
      ∑ σ : Fin (p ^ k), ∑ j : ZMod p, F (shiftLittleEndianDigit p k hp.pos σ β₀ j) := by
    calc (p : ℂ) * ∑ σ : Fin (p ^ k), F σ
        = ∑ _j : ZMod p, ∑ σ : Fin (p ^ k), F σ := by simp
      _ = ∑ j : ZMod p, ∑ σ : Fin (p ^ k), F (shiftLittleEndianDigit p k hp.pos σ β₀ j) :=
          Finset.sum_congr rfl fun j _ ↦ hshift j
      _ = ∑ σ : Fin (p ^ k), ∑ j : ZMod p, F (shiftLittleEndianDigit p k hp.pos σ β₀ j) :=
          Finset.sum_comm
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  apply mul_left_cancel₀ hp_ne
  rw [hmul, Finset.sum_eq_zero (fun σ _ ↦
    caseI_orbit_sum_eq_zero hp hq hpq hδm P lam lam0 t₁ t₂ σ hne), mul_zero]

end CaseI

/-! ### Case II: Tail-Digit Contradiction and Path-Coordinate Differences (Eqs. (13)–(17)) -/

section CaseII

/-- **Equations (13)–(14)**: If $r, s \in \{0, \dots, p^m - 1\}$ have $s - r = \tau > 0$ with
$\tau \in \mathcal{T}(p^m, p^{m-\delta}-1)$ (so $1 \le \tau \le p^{m-\delta} - 1$ or
$p^m - p^{m-\delta} + 1 \le \tau \le p^m - 1$), then $r$ and $s$ cannot agree on all lower
digits $0 \le i < m - \delta$; hence some path $\beta$ and position $\gamma$ satisfy
$r_{\pi_\beta(\gamma)} \neq s_{\pi_\beta(\gamma)}$. -/
theorem exists_path_digit_ne_of_mem_symmZCZSet {p m δ k : ℕ} (hp : 2 ≤ p) (hδm : δ < m)
    (P : PathPartition m δ k) {r s : Fin (p ^ m)} (hrs : r.1 < s.1)
    (hmem : (s.1 - r.1) ∈ InformationTheory.symmZCZSet (p ^ m) (p ^ (m - δ) - 1)) :
    ∃ (β : Fin k) (γ : Fin (P.len β)),
      InformationTheory.littleEndianDigit p m (by omega) r (P.embed β γ) ≠
        InformationTheory.littleEndianDigit p m (by omega) s (P.embed β γ) := by
  by_contra h_all_eq
  push Not at h_all_eq
  have hlow : ∀ i : Fin m, i.1 < m - δ →
      InformationTheory.littleEndianDigit p m (by omega) r i =
        InformationTheory.littleEndianDigit p m (by omega) s i := by
    intro i hi
    obtain ⟨β, γ, hπ⟩ := P.cover ⟨i.1, hi⟩
    have hembed : P.embed β γ = i := Fin.ext (congrArg (Fin.val (n := m - δ)) hπ)
    rw [← hembed]
    exact h_all_eq β γ
  have hr_sum := InformationTheory.sum_littleEndianDigit_mul_pow p m (by omega) r
  have hs_sum := InformationTheory.sum_littleEndianDigit_mul_pow p m (by omega) s
  let P_pred : Fin m → Prop := fun i ↦ i.1 < m - δ
  have hr_split := Finset.sum_filter_add_sum_filter_not (s := Finset.univ) P_pred
    (fun i : Fin m ↦ (InformationTheory.littleEndianDigit p m (by omega) r i).1 * p ^ i.1)
  have hs_split := Finset.sum_filter_add_sum_filter_not (s := Finset.univ) P_pred
    (fun i : Fin m ↦ (InformationTheory.littleEndianDigit p m (by omega) s i).1 * p ^ i.1)
  have hfilter_eq :
      (∑ i ∈ Finset.univ.filter P_pred,
        (InformationTheory.littleEndianDigit p m (by omega) r i).1 * p ^ i.1) =
      ∑ i ∈ Finset.univ.filter P_pred,
        (InformationTheory.littleEndianDigit p m (by omega) s i).1 * p ^ i.1 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hlow i (Finset.mem_filter.mp hi).2]
  have hdvd_diff : p ^ (m - δ) ∣ (s.1 - r.1) := by
    have hdiff_eq : s.1 - r.1 =
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ P_pred i),
          (InformationTheory.littleEndianDigit p m (by omega) s i).1 * p ^ i.1) -
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ P_pred i),
          (InformationTheory.littleEndianDigit p m (by omega) r i).1 * p ^ i.1) := by
      dsimp only [P_pred] at hfilter_eq
      rw [← hr_sum, ← hs_sum, ← hr_split, ← hs_split, hfilter_eq]
      exact Nat.add_sub_add_left _ _ _
    rw [hdiff_eq]
    refine Nat.dvd_sub ?_ ?_
    · refine Finset.dvd_sum fun i hi ↦ ?_
      have hge : m - δ ≤ i.1 := not_lt.mp (Finset.mem_filter.mp hi).2
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow p hge) _
    · refine Finset.dvd_sum fun i hi ↦ ?_
      have hge : m - δ ≤ i.1 := not_lt.mp (Finset.mem_filter.mp hi).2
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow p hge) _
  have hpos_diff : 0 < s.1 - r.1 := by omega
  have hge_pow : p ^ (m - δ) ≤ s.1 - r.1 := Nat.le_of_dvd hpos_diff hdvd_diff
  have hlt_pow : s.1 - r.1 < p ^ m := by omega
  have hpow_le : p ^ (m - δ) ≤ p ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m δ)
  have hpow_pos : 1 ≤ p ^ (m - δ) := Nat.one_le_pow _ _ (by omega)
  rw [InformationTheory.mem_symmZCZSet_iff] at hmem
  rcases hmem with ⟨_, hle1, _⟩ | ⟨hge2, _, _⟩
  · omega
  · have hmul_sub : p ^ m - (p ^ (m - δ) - 1) = (p ^ m - p ^ (m - δ)) + 1 := by omega
    have hdiv_s : s.1 / p ^ (m - δ) ≤ p ^ δ - 1 := by
      have hlt_mul : s.1 < p ^ δ * p ^ (m - δ) := by
        rw [← pow_add, show δ + (m - δ) = m by omega]; exact s.2
      have hlt_div : s.1 / p ^ (m - δ) < p ^ δ :=
        (Nat.div_lt_iff_lt_mul (by positivity)).mpr hlt_mul
      omega
    have hmod : (s.1 - r.1) % p ^ (m - δ) = 0 := Nat.mod_eq_zero_of_dvd hdvd_diff
    have hdiff_dm := Nat.div_add_mod (s.1 - r.1) (p ^ (m - δ))
    rw [hmod, add_zero] at hdiff_dm
    have hq_le : (s.1 - r.1) / p ^ (m - δ) ≤ p ^ δ - 1 :=
      le_trans (Nat.div_le_div_right (Nat.sub_le s.1 r.1)) hdiv_s
    have hupper : s.1 - r.1 ≤ p ^ m - p ^ (m - δ) := by
      calc s.1 - r.1 = p ^ (m - δ) * ((s.1 - r.1) / p ^ (m - δ)) := hdiff_dm.symm
        _ = ((s.1 - r.1) / p ^ (m - δ)) * p ^ (m - δ) := Nat.mul_comm _ _
        _ ≤ (p ^ δ - 1) * p ^ (m - δ) := Nat.mul_le_mul_right _ hq_le
        _ = p ^ δ * p ^ (m - δ) - 1 * p ^ (m - δ) := Nat.sub_mul _ _ _
        _ = p ^ m - p ^ (m - δ) := by
              rw [← pow_add, show δ + (m - δ) = m by omega, one_mul]
    omega

/-- **Equations (15)–(16)**: Shifting the little-endian digit of `x : Fin m → Fin p` at
`P.embed β₀ ⟨γ₀, hγ₀⟩` (for any `γ₀ < P.len β₀`) by `-j : ZMod p` changes `baseMVF` by
$(q / p) \cdot ((j \cdot (x_{\pi_{\beta_0}(\gamma_0 - 1)} +
x_{\pi_{\beta_0}(\gamma_0 + 1)})) \bmod p)$ plus
$\lambda_{\pi_{\beta_0}(\gamma_0)} (x_{\pi_{\beta_0}(\gamma_0)} - x'_{\pi_{\beta_0}(\gamma_0)})$,
where the lower neighbor vanishes when $\gamma_0 = 0$ and the upper neighbor vanishes when
$\gamma_0 + 1 = m_{\beta_0}$. -/
theorem baseMVF_sub_shift_eq {p q m δ k : ℕ} (hp : 0 < p) (hpq : p ∣ q)
    (P : PathPartition m δ k) (lam : Fin m → ZMod q) (lam0 : ZMod q)
    (β₀ : Fin k) (γ₀ : ℕ) (hγ₀_lt : γ₀ < P.len β₀) (j : ZMod p)
    (x : Fin m → Fin p) :
    let i₀ : Fin m := P.embed β₀ ⟨γ₀, hγ₀_lt⟩
    let d' : Fin p := ⟨(((x i₀).1 : ZMod p) - j).val, @ZMod.val_lt p ⟨hp.ne'⟩ _⟩
    let x' : Fin m → Fin p := Function.update x i₀ d'
    let nbr : ZMod p :=
      (if hprev : 1 ≤ γ₀ then ((x (P.embed β₀ ⟨γ₀ - 1, by omega⟩)).1 : ZMod p) else 0) +
        if hnext : γ₀ + 1 < P.len β₀ then
          ((x (P.embed β₀ ⟨γ₀ + 1, hnext⟩)).1 : ZMod p)
        else 0
    baseMVF P lam lam0 x - baseMVF P lam lam0 x' =
      ((q / p : ℕ) : ZMod q) * ((j * nbr).val : ZMod q) +
        lam i₀ * (((x i₀).1 : ZMod q) - ((d').1 : ZMod q)) := by
  intro i₀ d' x' nbr
  have : NeZero p := ⟨hp.ne'⟩
  have hx'_self : x' i₀ = d' := Function.update_self i₀ d' x
  have hx'_ne : ∀ i : Fin m, i ≠ i₀ → x' i = x i := fun i hi ↦ Function.update_of_ne hi d' x
  have hlin_diff :
      (∑ l : Fin m, lam l * ((x l).1 : ZMod q)) -
        (∑ l : Fin m, lam l * ((x' l).1 : ZMod q)) =
      lam i₀ * (((x i₀).1 : ZMod q) - ((d').1 : ZMod q)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hx'_self]
    have herase :
        (∑ l ∈ Finset.univ.erase i₀, lam l * ((x' l).1 : ZMod q)) =
          ∑ l ∈ Finset.univ.erase i₀, lam l * ((x l).1 : ZMod q) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [hx'_ne l (Finset.ne_of_mem_erase hl)]
    rw [herase]
    ring
  have hquad_diff :
      (∑ β : Fin k, ∑ γ : Fin (P.len β - 1),
        ((x (P.embed β ⟨γ.1, by omega⟩)).1 : ZMod q) *
          ((x (P.embed β ⟨γ.1 + 1, by omega⟩)).1 : ZMod q)) -
      (∑ β : Fin k, ∑ γ : Fin (P.len β - 1),
        ((x' (P.embed β ⟨γ.1, by omega⟩)).1 : ZMod q) *
          ((x' (P.embed β ⟨γ.1 + 1, by omega⟩)).1 : ZMod q)) =
      (((x i₀).1 : ZMod q) - ((d').1 : ZMod q)) *
        ((if hprev : 1 ≤ γ₀ then ((x (P.embed β₀ ⟨γ₀ - 1, by omega⟩)).1 : ZMod q) else 0) +
          if hnext : γ₀ + 1 < P.len β₀ then
            ((x (P.embed β₀ ⟨γ₀ + 1, hnext⟩)).1 : ZMod q)
          else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ β₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ β₀)]
    have hother_β :
        (∑ β ∈ Finset.univ.erase β₀, ∑ γ : Fin (P.len β - 1),
          ((x' (P.embed β ⟨γ.1, by omega⟩)).1 : ZMod q) *
            ((x' (P.embed β ⟨γ.1 + 1, by omega⟩)).1 : ZMod q)) =
        ∑ β ∈ Finset.univ.erase β₀, ∑ γ : Fin (P.len β - 1),
          ((x (P.embed β ⟨γ.1, by omega⟩)).1 : ZMod q) *
            ((x (P.embed β ⟨γ.1 + 1, by omega⟩)).1 : ZMod q) := by
      refine Finset.sum_congr rfl fun β hβ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
      have hne_β : β ≠ β₀ := Finset.ne_of_mem_erase hβ
      have h1 : P.embed β ⟨γ.1, by omega⟩ ≠ i₀ := fun h ↦ hne_β (P.embed_injective h).1
      have h2 : P.embed β ⟨γ.1 + 1, by omega⟩ ≠ i₀ := fun h ↦ hne_β (P.embed_injective h).1
      rw [hx'_ne _ h1, hx'_ne _ h2]
    rw [hother_β]
    let g_term : (Fin m → Fin p) → (β : Fin k) → Fin (P.len β - 1) → ZMod q := fun y β γ ↦
      ((y (P.embed β ⟨γ.1, by omega⟩)).1 : ZMod q) *
        ((y (P.embed β ⟨γ.1 + 1, by omega⟩)).1 : ZMod q)
    have hdiff_β₀ :
        (∑ γ : Fin (P.len β₀ - 1), g_term x β₀ γ) - (∑ γ : Fin (P.len β₀ - 1), g_term x' β₀ γ) =
        ∑ γ : Fin (P.len β₀ - 1), (g_term x β₀ γ - g_term x' β₀ γ) :=
      (Finset.sum_sub_distrib _ _).symm
    have hterm_γ : ∀ γ : Fin (P.len β₀ - 1),
        g_term x β₀ γ - g_term x' β₀ γ =
          (if hprev : 1 ≤ γ₀ ∧ γ.1 = γ₀ - 1 then
            (((x i₀).1 : ZMod q) - ((d').1 : ZMod q)) *
              ((x (P.embed β₀ ⟨γ₀ - 1, by omega⟩)).1 : ZMod q)
          else 0) +
          (if γ.1 = γ₀ then
            (((x i₀).1 : ZMod q) - ((d').1 : ZMod q)) *
              (if hnext : γ₀ + 1 < P.len β₀ then
                ((x (P.embed β₀ ⟨γ₀ + 1, hnext⟩)).1 : ZMod q)
              else 0)
          else 0) := by
      intro γ
      dsimp only [g_term]
      have hne_pair : P.embed β₀ ⟨γ.1, by omega⟩ ≠ P.embed β₀ ⟨γ.1 + 1, by omega⟩ := by
        intro h
        have hidx : (⟨γ.1, by omega⟩ : Fin (P.len β₀)) = ⟨γ.1 + 1, by omega⟩ :=
          (P.π β₀).injective (Fin.ext (congrArg (Fin.val (n := m)) h))
        have := congrArg Fin.val hidx
        dsimp at this; omega
      by_cases hγ1 : 1 ≤ γ₀ ∧ γ.1 = γ₀ - 1
      · have hnot2 : γ.1 ≠ γ₀ := by omega
        have heq_r : P.embed β₀ ⟨γ.1 + 1, by omega⟩ = i₀ := by
          dsimp only [i₀]; congr 1; ext; dsimp; omega
        have hne_l : P.embed β₀ ⟨γ.1, by omega⟩ ≠ i₀ := by rw [← heq_r]; exact hne_pair
        have heq_l : P.embed β₀ ⟨γ.1, by omega⟩ = P.embed β₀ ⟨γ₀ - 1, by omega⟩ := by
          congr 1; ext; dsimp; omega
        rw [heq_r, hx'_self, hx'_ne _ hne_l, heq_l,
          dite_eq_left hγ1, ite_eq_right hnot2, add_zero]
        ring
      · by_cases hγ2 : γ.1 = γ₀
        · have heq_l : P.embed β₀ ⟨γ.1, by omega⟩ = i₀ := by
            dsimp only [i₀]; congr 1; ext; dsimp; omega
          have hne_r : P.embed β₀ ⟨γ.1 + 1, by omega⟩ ≠ i₀ := by
            rw [← heq_l]; exact hne_pair.symm
          have hnext : γ₀ + 1 < P.len β₀ := by omega
          have heq_r : P.embed β₀ ⟨γ.1 + 1, by omega⟩ = P.embed β₀ ⟨γ₀ + 1, hnext⟩ := by
            congr 1; ext; dsimp; omega
          rw [heq_l, hx'_self, hx'_ne _ hne_r, heq_r,
            dite_eq_right hγ1, ite_eq_left hγ2, dite_eq_left hnext, zero_add]
          ring
        · have hne_l : P.embed β₀ ⟨γ.1, by omega⟩ ≠ i₀ := by
            intro h
            have hidx := congrArg Fin.val
              ((P.π β₀).injective (Fin.ext (congrArg (Fin.val (n := m)) h)))
            dsimp at hidx; omega
          have hne_r : P.embed β₀ ⟨γ.1 + 1, by omega⟩ ≠ i₀ := by
            intro h
            have hidx := congrArg Fin.val
              ((P.π β₀).injective (Fin.ext (congrArg (Fin.val (n := m)) h)))
            dsimp at hidx; omega
          rw [hx'_ne _ hne_l, hx'_ne _ hne_r, dite_eq_right hγ1, ite_eq_right hγ2]
          ring
    have hsum1 :
        (∑ γ : Fin (P.len β₀ - 1),
          if hprev : 1 ≤ γ₀ ∧ γ.1 = γ₀ - 1 then
            (((x i₀).1 : ZMod q) - ((d').1 : ZMod q)) *
              ((x (P.embed β₀ ⟨γ₀ - 1, by omega⟩)).1 : ZMod q)
          else 0) =
        (((x i₀).1 : ZMod q) - ((d').1 : ZMod q)) *
          (if hprev : 1 ≤ γ₀ then ((x (P.embed β₀ ⟨γ₀ - 1, by omega⟩)).1 : ZMod q) else 0) := by
      by_cases hprev : 1 ≤ γ₀
      · let γ_prev : Fin (P.len β₀ - 1) := ⟨γ₀ - 1, by omega⟩
        rw [dite_eq_left hprev, Finset.sum_eq_single γ_prev]
        · exact dite_eq_left ⟨hprev, rfl⟩
        · intro γ _ hγ
          exact dite_eq_right (fun h ↦ hγ (Fin.ext h.2))
        · intro h; exact absurd (Finset.mem_univ γ_prev) h
      · rw [dite_eq_right hprev, mul_zero]
        exact Finset.sum_eq_zero fun γ _ ↦ dite_eq_right (fun h ↦ hprev h.1)
    have hsum2 :
        (∑ γ : Fin (P.len β₀ - 1),
          if γ.1 = γ₀ then
            (((x i₀).1 : ZMod q) - ((d').1 : ZMod q)) *
              (if hnext : γ₀ + 1 < P.len β₀ then
                ((x (P.embed β₀ ⟨γ₀ + 1, hnext⟩)).1 : ZMod q)
              else 0)
          else 0) =
        (((x i₀).1 : ZMod q) - ((d').1 : ZMod q)) *
          (if hnext : γ₀ + 1 < P.len β₀ then
            ((x (P.embed β₀ ⟨γ₀ + 1, hnext⟩)).1 : ZMod q)
          else 0) := by
      by_cases hnext : γ₀ + 1 < P.len β₀
      · let γ_cur : Fin (P.len β₀ - 1) := ⟨γ₀, by omega⟩
        rw [Finset.sum_eq_single γ_cur]
        · exact ite_eq_left rfl
        · intro γ _ hγ
          exact ite_eq_right (fun h ↦ hγ (Fin.ext h))
        · intro h; exact absurd (Finset.mem_univ γ_cur) h
      · rw [dite_eq_right hnext, mul_zero]
        exact Finset.sum_eq_zero fun γ _ ↦ ite_eq_right (fun h ↦ by omega)
    have hβ₀_total :
        (∑ γ : Fin (P.len β₀ - 1), g_term x β₀ γ) - (∑ γ : Fin (P.len β₀ - 1), g_term x' β₀ γ) =
        (((x i₀).1 : ZMod q) - ((d').1 : ZMod q)) *
          ((if hprev : 1 ≤ γ₀ then ((x (P.embed β₀ ⟨γ₀ - 1, by omega⟩)).1 : ZMod q) else 0) +
            if hnext : γ₀ + 1 < P.len β₀ then
              ((x (P.embed β₀ ⟨γ₀ + 1, hnext⟩)).1 : ZMod q)
            else 0) := by
      rw [hdiff_β₀]
      simp_rw [hterm_γ]
      rw [Finset.sum_add_distrib, hsum1, hsum2]
      ring
    calc ((∑ γ : Fin (P.len β₀ - 1), g_term x β₀ γ) +
          ∑ β ∈ Finset.univ.erase β₀, ∑ γ : Fin (P.len β - 1), g_term x β γ) -
        ((∑ γ : Fin (P.len β₀ - 1), g_term x' β₀ γ) +
          ∑ β ∈ Finset.univ.erase β₀, ∑ γ : Fin (P.len β - 1), g_term x β γ)
        = (∑ γ : Fin (P.len β₀ - 1), g_term x β₀ γ) -
            (∑ γ : Fin (P.len β₀ - 1), g_term x' β₀ γ) := by ring
      _ = _ := hβ₀_total
  have hd_mod : (((x i₀).1 : ZMod p) - ((d').1 : ZMod p)) = j := by
    dsimp only [d']
    rw [ZMod.natCast_zmod_val]
    ring
  have hsub := mul_div_mul_sub_eq hp hpq (x i₀).1 d'.1 j hd_mod
  have hnbr_val :
      ((if hprev : 1 ≤ γ₀ then (x (P.embed β₀ ⟨γ₀ - 1, by omega⟩)).1 else 0) +
        (if hnext : γ₀ + 1 < P.len β₀ then (x (P.embed β₀ ⟨γ₀ + 1, hnext⟩)).1 else 0) : ZMod p) =
      nbr := by
    dsimp only [nbr]
    split_ifs <;> simp
  have hprod := mul_div_mul_natCast_eq hp hpq j.val
    ((if hprev : 1 ≤ γ₀ then (x (P.embed β₀ ⟨γ₀ - 1, by omega⟩)).1 else 0) +
      if hnext : γ₀ + 1 < P.len β₀ then (x (P.embed β₀ ⟨γ₀ + 1, hnext⟩)).1 else 0)
    (j * nbr) (by rw [ZMod.natCast_zmod_val, Nat.cast_add, hnbr_val])
  have hquad_scaled :
      ((q / p : ℕ) : ZMod q) *
        ((((x i₀).1 : ZMod q) - ((d').1 : ZMod q)) *
          ((if hprev : 1 ≤ γ₀ then ((x (P.embed β₀ ⟨γ₀ - 1, by omega⟩)).1 : ZMod q) else 0) +
            if hnext : γ₀ + 1 < P.len β₀ then
              ((x (P.embed β₀ ⟨γ₀ + 1, hnext⟩)).1 : ZMod q)
            else 0)) =
      ((q / p : ℕ) : ZMod q) * ((j * nbr).val : ZMod q) := by
    have hcast_nbr :
        ((if hprev : 1 ≤ γ₀ then ((x (P.embed β₀ ⟨γ₀ - 1, by omega⟩)).1 : ZMod q) else 0) +
          if hnext : γ₀ + 1 < P.len β₀ then
            ((x (P.embed β₀ ⟨γ₀ + 1, hnext⟩)).1 : ZMod q)
          else 0) =
        (((if hprev : 1 ≤ γ₀ then (x (P.embed β₀ ⟨γ₀ - 1, by omega⟩)).1 else 0) +
          if hnext : γ₀ + 1 < P.len β₀ then
            (x (P.embed β₀ ⟨γ₀ + 1, hnext⟩)).1
          else 0 : ℕ) : ZMod q) := by
      split_ifs <;> simp
    rw [hcast_nbr, ← mul_assoc, hsub, mul_assoc, ← Nat.cast_mul, hprod]
  rw [baseMVF_def, baseMVF_def]
  calc (((q / p : ℕ) : ZMod q) *
          (∑ β : Fin k, ∑ γ : Fin (P.len β - 1),
            ((x (P.embed β ⟨γ.1, by omega⟩)).1 : ZMod q) *
              ((x (P.embed β ⟨γ.1 + 1, by omega⟩)).1 : ZMod q)) +
        (∑ l : Fin m, lam l * ((x l).1 : ZMod q)) + lam0) -
      (((q / p : ℕ) : ZMod q) *
          (∑ β : Fin k, ∑ γ : Fin (P.len β - 1),
            ((x' (P.embed β ⟨γ.1, by omega⟩)).1 : ZMod q) *
              ((x' (P.embed β ⟨γ.1 + 1, by omega⟩)).1 : ZMod q)) +
        (∑ l : Fin m, lam l * ((x' l).1 : ZMod q)) + lam0)
      = ((q / p : ℕ) : ZMod q) *
          ((∑ β : Fin k, ∑ γ : Fin (P.len β - 1),
              ((x (P.embed β ⟨γ.1, by omega⟩)).1 : ZMod q) *
                ((x (P.embed β ⟨γ.1 + 1, by omega⟩)).1 : ZMod q)) -
            (∑ β : Fin k, ∑ γ : Fin (P.len β - 1),
              ((x' (P.embed β ⟨γ.1, by omega⟩)).1 : ZMod q) *
                ((x' (P.embed β ⟨γ.1 + 1, by omega⟩)).1 : ZMod q))) +
          ((∑ l : Fin m, lam l * ((x l).1 : ZMod q)) -
            (∑ l : Fin m, lam l * ((x' l).1 : ZMod q))) := by ring
    _ = ((q / p : ℕ) : ZMod q) * ((j * nbr).val : ZMod q) +
          lam i₀ * (((x i₀).1 : ZMod q) - ((d').1 : ZMod q)) := by
        rw [hquad_diff, hquad_scaled, hlin_diff]

end CaseII

end Papers.arxiv_2305_01442
