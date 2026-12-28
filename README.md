# Positivity of the difference of two-site and one-site erasure sums on four qubits

## Original statement

For every four-qubit density matrix $\rho$, does the sum of the six two-site erasures dominate the sum of the four one-site erasures in positive semidefinite order, $T_2(\rho)-T_1(\rho)\succeq 0$?

## Source or original work

Jagrit Vats introduces the erasure sums in a study of depolarizing channels. He poses the positivity conjecture separately and makes the interpretation of the map as an entanglement witness conditional on it.

## Definitions and assumptions

Let $V=\{0,1,2,3\}$ index the factors of $(\mathbb C^2)^{\otimes 4}$. The matrix $\rho$ is positive semidefinite with trace one. For $S\subseteq V$ take the partial trace over $S$ and put the unnormalized identity $I_S$ back at those sites in the original tensor order. Sum once over each unordered subset of the indicated size, $$T_m(\rho)=\sum_{S\subseteq V,\ |S|=m}(\operatorname{Tr}_S\rho)\otimes I_S,\qquad m\in\{1,2\}.$$ There is no averaging over subsets. The difference must have nonnegative expectation on every vector of the four-qubit space.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section 4. Conjecture 4.1 on positivity of the difference of erasure sums

https://raw.githubusercontent.com/jagritvats/quantum-channel-majorization/63cc7994bd3b69c6b6f47cb70f8c046d52fc2a43/paper.tex

Paper 6b322167d9872c83a3455339 / 3 / positivity

SHA-256: 5ca461fee70adb408a61b700a5fc2171736897e1eb855e977bc9696d69f6cdeb

Section 4, Conjecture 4.1 on positivity, paper.tex lines 163 to 167

$T_2(\rho) - T_1(\rho) \succeq 0$ for every four-qubit state $\rho$.
