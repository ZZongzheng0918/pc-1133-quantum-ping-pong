# PC-1133 · A formal construction by backward evolution

The proof answers the [registered question](https://openrsi.foundation/openrsi-physics/#commons/p/PC-1133) in dimension one. The [two-page note](../output/pdf/threshold.pdf) gives the mathematical argument used in Lean. The [Chinese derivation](volterra-zh.md) gives additional details. The [earlier manuscript](../output/pdf/quantum-ping-pong.pdf) takes a different approach using an explicit amplitude and phase. Its periodic examples and extensions have not been formalized here.

## How localization survives

The endpoint $a(x)=1/(1+x^2)$ belongs to the kernel of the limiting operator $-\partial_x^2+W$, with $W=6a-8a^2$. At every finite nonnegative time we add the strictly positive function $e^{-32t}a$. The lower bound that excludes zero energy need not be uniform in time. The shrinking perturbation is also the forcing term for a backward evolution from the limiting state.

For $t<0$ the coefficient is held fixed at one. This makes the potential bounded on the full time axis. On $t\ge0$ it agrees with a smooth extension across zero. Only identity (1) on the nonnegative half-line enters the physical evolution. There is no sign or periodicity assumption in the registered existential statement.

## Correspondence with the two-page proof

| Step | Principal Lean declarations | Mathematical content |
|---|---|---|
| (1) | `Ping.admissible_V`, `Ping.station`, `Ping.background_laplace` | Smooth restriction, uniform decay and the distributional stationary equation |
| (2)–(3) | `Ping.no_real_mode`, `Ping.weak_regular`, `Ping.weak_component`, `Ping.no_frozen` | Excludes every real energy on the specified complex Sobolev domain |
| (4) | `Ping.future_fixed`, `Ping.correction` | Bounded continuous fixed point, contraction constant $7/32$ and correction bound |
| (5) | `Ping.spectral_symbol`, `Ping.stationary_integral`, `Ping.adjusted`, `Ping.raw_duhamel` | Correct Fourier sign, two factors of $2\pi$, integration and change of picture |
| (6) and tail | `Ping.raw_ne`, `Ping.raw_limit`, `Ping.localized_of_limit` | Positive initial norm, strong limit and one radius for all nonnegative times |
| Conclusion | `Ping.full`, `exists_quantum_ping_pong` | Normalized solution of the registered problem |

The numerical constant $1/24$ in (6) is a short consequence of the two bounds in the note. The formal proof uses the strong limit directly. The physical statement is expressed by the given Duhamel equation in $L^2$. No extra spectral theorem or scattering conjecture is an assumption.

## Technical points for review

* `Weak.lean` constructs a compactly supported primitive of any smooth compactly supported real test function of mean zero. A fixed smooth bump of mass one then identifies functions of zero weak derivative as constants. This justifies passing to classical representatives.
* `Chart.lean` implements the volume-preserving coordinate as an isometric equivalence. The first derivative belongs to $L^2$ by Sobolev monotonicity. Testing in the coordinate yields the two weak real equations for both components.
* `Generator.lean` applies the Fourier identity almost everywhere before differentiating pairings against arbitrary $L^2$ test vectors. The dominating function is the absolute product of two $L^2$ functions. This avoids differentiating an arbitrary pointwise representative of a Hilbert-space trajectory.
* `Localization.lean` uses density of compactly supported functions, a directed open cover and compactness of a bounded time interval. In particular the strict inequality in the tail-mass requirement holds.

[Build instructions and scope](../formal/README.md) · [Research record](../log.md)
