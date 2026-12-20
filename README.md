# 有限域孪生素多项式的一致移位估计

在固定有限域 $\mathbb F_q$ 上，令 $\pi_2(n,h)$ 是使 $f$ 与 $f+h$ 同时不可约的首一 $n$ 次多项式 $f$ 的个数。这里研究平移 $f\mapsto f+h$。移位 $h$ 可以随次数 $n$ 改变。

[Lean 源码](UniformTranslations.lean) · [公理检查](CheckTranslations.lean) · [上游已验收模块](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/adc097568da77a9214847dc8f55f010e9b348dbd/lean/Conjectures/TwinPrimes/FqsawinSs2022TwinPrimes.lean)

## 结论

设 $q=p^a$，其中 $p$ 是素数。适用范围为 $q>685090p^2$，另含特征二的 $q\ge 2^{19}$。可以先选定 $c,C>0$，再允许任意 $n$ 和非零移位 $\deg h<n$。对所有这些移位同时有

$$
\left|\frac{n^2\pi_2(n,h)}{q^n\mathfrak S(h)}-1\right|
\le Cq^{-cn}.
$$

常数可依赖域。给定正误差 $\varepsilon$，同一个起始次数适用于全部这些移位。取 $\varepsilon=1/2$ 可得存在性。

| Lean 声明 | 用途 |
| --- | --- |
| [`SSTwin.singular_min`](UniformTranslations.lean#L217) | 对任意 $q\ge 3$ 和非零 $h$，证明 $\mathfrak S(h)\ge\mathfrak S(1)>0$ |
| [`SSTwin.allPairs`](UniformTranslations.lean#L138) | 对奇特征和特征二的计数给出统一绝对误差界 |
| [`SSTwin.uniform_bound`](UniformTranslations.lean#L249) | 归一化后保留同一组常数，不需要再乘 $n^2$ |
| [`SSTwin.uniform_epsilon`](UniformTranslations.lean#L269) | 先选择次数下界，再选择移位 |
| [`SSTwin.eventually_pairs`](UniformTranslations.lean#L292) | 对所有充分大的次数和所有允许的移位，给出不可约对的系数向量见证 |

## 证明思路与适用边界

奇特征分支调用上游 `Conjectures.Goldbach.TgfqtTwins51`，其中绝对误差已经对移位统一。特征二分支调用 `FunctionFieldCharTwoUniformShifts`，用 `FqtAssembly.count_error` 统一控制去除素数幂权重的误差。计数和奇异级数沿用上游的 `TwinWindow.total` 与 `TwinWindow.singular`。

令 $r=q^{\deg P}$。当首一不可约多项式 $P$ 整除 $h$ 时，对应欧拉因子为 $r/(r-1)$，否则为 $1-1/(r-1)^2$。前者大于后者。逐项与 $h=1$ 的有限乘积比较，再用两侧乘积收敛性取极限，即得统一正下界。因此除以主项时只需用 $\mathfrak S(1)$ 控制常数。

[站内大域一致移位题](https://www.goldbach.tech/problems/twin-primes/?lang=zh&lemma=L-twin-primes-fqsawin-large-q-uniform-e-zero#roadmap) 还要求一般斜率 $u$，并覆盖每个奇数域阶 $q\ge1087$ 及 $q=625$。本说明只覆盖上述域阶限制下的 $u=1$。当 $u\ne1$ 时，首项修正强制 $\deg h=n$。本结果也未给出 Gou 题的固定 $1/24$ 节省。

## 复验

依赖上游 `adc097568da77a9214847dc8f55f010e9b348dbd`，Lean 4.36.0，Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在本仓库根目录使用安装了 Git 和 elan 的 Bash 环境运行以下命令。首次编译上游依赖需要额外时间和磁盘空间。

```bash
git clone https://github.com/CGandGameEngineLearner/goldbach-proofs.git upstream
git -C upstream checkout --detach adc097568da77a9214847dc8f55f010e9b348dbd
cp UniformTranslations.lean CheckTranslations.lean upstream/lean/
cd upstream/lean
lake exe cache get
lake build Conjectures.TwinPrimes.FqsawinSs2022TwinPrimes
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o UniformTranslations.olean UniformTranslations.lean
lake env bash -c 'LEAN_PATH=".:$LEAN_PATH" lean -DautoImplicit=false -DrelaxedAutoImplicit=false CheckTranslations.lean'
```

本地使用已编译的上游依赖复核了源码。五项 `#print axioms` 均只列出 `propext`、`Classical.choice`、`Quot.sound`。这些扩展为本地复验的研究成果，未单独经过站方验收。

## 来源

- [Sawin 与 Shusterman 的论文](https://doi.org/10.4007/annals.2022.196.2.1) 给出大域孪生素多项式结果。
- [zcxiaobao 的 SS2022 形式化](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/adc097568da77a9214847dc8f55f010e9b348dbd) 提供奇特征计数估计及公共定义。
- [wcwishson 的特征二一致移位模块](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/adc097568da77a9214847dc8f55f010e9b348dbd/lean/Conjectures/TwinPrimes/FunctionFieldCharTwoUniformShifts.lean) 及其依赖提供特征二估计和欧拉乘积收敛性。

上游 Goldbach Proofs 使用 [Apache License 2.0](LICENSE.upstream)。这里改写了计数、欧拉乘积及误差估计之间的衔接，并单独给出与移位无关的归一化和存在性推论。
