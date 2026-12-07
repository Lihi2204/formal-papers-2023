# A Small Morphism Giving Abelian Repetition Threshold Less Than 2

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of James D. Currie and Narad Rampersad, *"A small morphism giving Abelian repetition threshold less than 2"* (`arXiv:2312.16665v1`, December 2023).

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *A small morphism giving Abelian repetition threshold less than 2*
- **Author(s)**: James D. Currie, Narad Rampersad (Department of Mathematics & Statistics, The University of Winnipeg)
- **Copyright**: Copyright © 2023 James D. Currie, Narad Rampersad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.16665 (`arXiv:2312.16665v1`, submitted 2023-12-27); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2312.16665v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, remark, lemma, corollary, finite-search claim, and theorem in `arXiv:2312.16665v1` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems or open-conjecture hypotheses:

1. **8-letter cyclic morphism and fixed point**: Over $\Sigma = \mathrm{Fin}\, 8$, the cyclic shift $\sigma(a) = a + 1 \pmod 8$ (`Papers.arxiv_2312_16665.sigmaLetter`, `Papers.arxiv_2312_16665.sigmaWord`) and the $13$-uniform cyclic substitution $f(0) = 0740103050260$, $f(\sigma^n(0)) = \sigma^n(f(0))$ (`Papers.arxiv_2312_16665.crSubst`) generate the infinite fixed point $f^\omega(0) : \mathbb{N} \to \mathrm{Fin}\, 8$ (`Papers.arxiv_2312_16665.crWord`) and finite iterates $f^n(0)$ (`Papers.arxiv_2312_16665.crIter`).
2. **Preimages and anagrams (Section 3)**: For anagram factors $X_1 \sim X_2$ parsed as $X_i = s_i f(x_i) p_i$ with proper boundary pieces $|s_i|, |p_i| \le 12$, the length difference satisfies $||x_1| - |x_2|| \le 1$, any excess $|x_1|_k \ge |x_2|_k + 1$ forces $a_2 = k$ or $b_2 = k$, any double excess $|x_1|_k \ge |x_2|_k + 2$ forces $a_1 x_1 b_1 \sim a_2 x_2 b_2$, and there always exist balanced extensions $\hat{x}_i$ with $\hat{x}_1 \sim \hat{x}_2$.
3. **Preimage descent and geometric bound (Section 4)**: Every Abelian factor $X_1 Y X_2$ in $f^\omega(0)$ with $|X_1| \ge 24n$ ($n > 1$) descends to a preimage Abelian factor $\hat{x}_1 \hat{y} \hat{x}_2$ in $f^\omega(0)$ satisfying $|X_1 Y| \ge \frac{13n}{n+1}|\hat{x}_1 \hat{y}|$ and $\frac{|X_1 Y X_2|}{|X_1 Y|} \le \frac{|\hat{x}_1 \hat{y} \hat{x}_2|}{|\hat{x}_1 \hat{y}|} + \frac{72}{|X_1 Y|}$, yielding the global upper bound $c + \frac{3/n}{1 - (n+1)/(13n)}$ from a bounded-length check $|x_1| \le 24n$.
4. **Search depth reduction (Section 5)**: Using shift equivalence to the length-$11$ prefix `07401030502` and contraction under $g(x) = \lfloor(x + 24)/13\rfloor$, any Abelian factor of $f^\omega(0)$ with $|X_1| \le 1000$ and exponent $> 1.713$ must appear (up to cyclic shift) inside $f^5(0)$.
5. **Kernel-verified finite search and Main Theorem (Section 6 & Introduction)**: Base-$1024$ packed letter-count certificates verify inside Lean's kernel that every Abelian factor $X_1 Y X_2$ of $f^\omega(0)$ (and of $f^5(0)$) with $|X_1| \le 1000$ has exponent at most $841 / 491$ (attained in $f^5(0)$ at $|X_1| = 350, |Y| = 141$). Specializing Corollary 1 at $n = 1000 / 24$ and $c = 841 / 491$ gives avoidance of Abelian powers above $438808 / 245009 < 876775 / 489527$, establishing $9 / 8 \le \mathrm{ART}(8) \le 438808 / 245009 < 876775 / 489527 < 9 / 5$.

## Section-to-Module Mapping

| Paper section | Module | Key declarations |
|:--- |:--- |:--- |
| Foundations (words, morphisms, `ART(n)`) | `PaperLib.Combinatorics.Words.AbelianPower`, `PaperLib.Combinatorics.Words.UniformMorphism` | `List.IsAnagram`, `List.IsAbelianFactor`, `List.abelianExponent`, `List.AvoidsAbelianPowerAbove`, `List.abelianRepetitionThreshold`, `List.subst`, `List.morphFixedPoint` |
| Section 2: Preliminaries & alignment | `Papers.arxiv_2312_16665.Morphism` | `Papers.arxiv_2312_16665.sigmaLetter`, `Papers.arxiv_2312_16665.sigmaWord`, `Papers.arxiv_2312_16665.crSubst`, `Papers.arxiv_2312_16665.crWord`, `Papers.arxiv_2312_16665.crIter`, `Papers.arxiv_2312_16665.count_subst_crSubst`, `Papers.arxiv_2312_16665.dvd_index_of_infSlice_eq_crSubst` |
| Section 3: Preimages and anagrams | `Papers.arxiv_2312_16665.PreimageAnagrams` | `Papers.arxiv_2312_16665.abs_length_sub_le_one_of_boundary_parse`, `Papers.arxiv_2312_16665.eq_some_or_eq_some_of_count_add_one_le`, `Papers.arxiv_2312_16665.isAnagram_of_count_add_two_le`, `Papers.arxiv_2312_16665.exists_hat_isAnagram` |
| Section 4: Preimages of Abelian powers | `Papers.arxiv_2312_16665.AbelianPowerPreimage` | `Papers.arxiv_2312_16665.exists_extended_preimage_crWord`, `Papers.arxiv_2312_16665.exists_abelianFactor_preimage`, `Papers.arxiv_2312_16665.abelianExponent_le_of_bounded_le`, `Papers.arxiv_2312_16665.avoidsAbelianPowerAbove_crWord_of_bounded` |
| Section 5: Search depth | `Papers.arxiv_2312_16665.SearchDepth` | `Papers.arxiv_2312_16665.ShiftEquiv`, `Papers.arxiv_2312_16665.exists_shiftEquiv_infix_prefix_eleven_of_length_two`, `Papers.arxiv_2312_16665.searchStep`, `Papers.arxiv_2312_16665.shiftEquiv_infix_infPrefix_of_searchStep_iter_le_two`, `Papers.arxiv_2312_16665.exists_infix_crIter_five_of_gt` |
| Section 6: Finite search certificates | `Papers.arxiv_2312_16665.PackedCounts`, `Papers.arxiv_2312_16665.FiniteSearchCert`, `Papers.arxiv_2312_16665.FiniteSearch` | `Papers.arxiv_2312_16665.f7Words`, `Papers.arxiv_2312_16665.mem_f7Words_of_length_seven`, `Papers.arxiv_2312_16665.abelianExponent_le_crWord_of_le_1000`, `Papers.arxiv_2312_16665.abelianExponent_le_crIter_five`, `Papers.arxiv_2312_16665.exists_abelianFactor_crIter_five_eq`, `Papers.arxiv_2312_16665.not_exists_abelianFactor_crWord_gt_1713` |
| Section 6 & Section 1: Main Theorem & `ART(8)` | `Papers.arxiv_2312_16665.MainTheorem` | `Papers.arxiv_2312_16665.avoidsAbelianPowerAbove_crWord_exact`, `Papers.arxiv_2312_16665.avoidsAbelianPowerAbove_crWord`, `Papers.arxiv_2312_16665.avoidsAbelianPowerGt_crWord`, `Papers.arxiv_2312_16665.not_exists_abelianFactor_crWord_gt_main`, `Papers.arxiv_2312_16665.abelianRepetitionThreshold_eight_le`, `Papers.arxiv_2312_16665.abelianRepetitionThreshold_eight_lt_nine_fifths`, `Papers.arxiv_2312_16665.nine_eighths_le_abelianRepetitionThreshold_eight` |
