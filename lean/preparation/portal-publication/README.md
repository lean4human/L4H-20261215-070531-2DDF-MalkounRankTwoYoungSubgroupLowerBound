# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Malkoun’s uniform lower-bound question for two Young subgroups and rank-two matrices

## Original statement

    For each natural number \(n\), write \([n]=\{1,\ldots,n\}\). Choose any two equivalence relations \(r_1,r_2\) on \([n]\) and let \(G=\{\sigma\in S_n:\sigma(i)\mathrel{r_1}i\text{ for all }i\}\) and \(K=\{\tau\in S_n:\tau(i)\mathrel{r_2}i\text{ for all }i\}\). For a complex Hermitian positive semidefinite matrix \(H=(h_{ij})\in M_n(\mathbb C)\), define
    \[
    f_{G,K}(H)=\sum_{\sigma\in G}\sum_{\tau\in K}\prod_{i=1}^n h_{\sigma(i),\tau(i)}.
    \]
    For every \(n,G,K\), is there a real constant \(c>0\), depending only on \(n,G,K\), such that every such matrix \(H\) of rank exactly \(2\) satisfies
    \[
    \operatorname{Re} f_{G,K}(H)\ \ge c\prod_{i=1}^n h_{ii}\,?
    \]

## Source or original work

    Joseph Malkoun, Do these cousins of permanents satisfy the following inequality?, MathOverflow 456248, revision 8, October 14, 2023. Adapted under CC BY-SA 4.0.

## Definitions and assumptions

    Use exactly rank two. Each subgroup consists of the permutations preserving the classes of its own equivalence relation.
