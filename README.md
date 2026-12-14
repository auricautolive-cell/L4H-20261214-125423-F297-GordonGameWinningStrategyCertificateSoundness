# Soundness of winning strategy certificates for the Gordon game

## Original statement

A certificate that follows the designated winner’s legal choices and every legal opposing continuation determines the winner. At each leaf the opponent must be unable to move. Evaluating the game to any depth at least the certificate depth gives the certified winner.

## Source or original work

Tong Niu, study of the Gordon game on small finite groups, first arXiv edition, December 2026.

## Definitions and assumptions

Take a finite state space with the Gordon legality rule. A move must use a new step and reach a new position. The certificate specifies which player is to move and bounds the length of every continuation.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

The Gordon game of a group of order at most 22: a complete table, two corrections, and the parity of the prolonger

https://arxiv.org/pdf/2612.15582v1

File SHA-256: 9bc01f4927c806679bb43da05166f4f9cf00b1bb3cdee04afdd92dcc0e41fc6f

Page 4, Section 3.2, winning-strategy certificates

every terminal position has the opponent to move with no legal move
