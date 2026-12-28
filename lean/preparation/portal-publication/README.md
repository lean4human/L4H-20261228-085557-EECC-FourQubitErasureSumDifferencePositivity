# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Positivity of the difference of two-site and one-site erasure sums on four qubits

## Original statement

    For every four-qubit density matrix $\rho$, does the sum of the six two-site erasures dominate the sum of the four one-site erasures in positive semidefinite order, $T_2(\rho)-T_1(\rho)\succeq 0$?

## Source or original work

    Jagrit Vats introduces the erasure sums in a study of depolarizing channels. He poses the positivity conjecture separately and makes the interpretation of the map as an entanglement witness conditional on it.

## Definitions and assumptions

    Let $V=\{0,1,2,3\}$ index the factors of $(\mathbb C^2)^{\otimes 4}$. The matrix $\rho$ is positive semidefinite with trace one. For $S\subseteq V$ take the partial trace over $S$ and put the unnormalized identity $I_S$ back at those sites in the original tensor order. Sum once over each unordered subset of the indicated size, $$T_m(\rho)=\sum_{S\subseteq V,\ |S|=m}(\operatorname{Tr}_S\rho)\otimes I_S,\qquad m\in\{1,2\}.$$ There is no averaging over subsets. The difference must have nonnegative expectation on every vector of the four-qubit space.
