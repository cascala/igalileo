---
title: How far does the ball fly?
---

# How far does the ball fly?

You throw a ball at `= speed` metres per second, `= angle` degrees above the ground. Where does it land?
Change a number below, and the answer, the curve and the text all follow.

```galileo
speed = 20;
angle = 40;
g = 981/100;
```

## The distance

The ball moves sideways at a steady $v\cos\theta$, while gravity $g$ pulls it down. It is back on the ground after
$t = 2v\sin\theta/g$ seconds, so it lands at a distance

$$v\cos\theta \cdot \frac{2v\sin\theta}{g} = \frac{v^2\sin 2\theta}{g}.$$

```galileo
theta = angle*pi/180;
distance = speed^2*sin(2*theta)/g
```

That is about **`= round(eval(distance), 1)` metres**, after `= round(eval(2*speed*sin(theta)/g), 1)` seconds in the
air. At its highest point the ball is `= round(eval(speed^2*sin(theta)^2/(2*g)), 1)` metres up.

## The path

```galileo
path = plot(x*tan(theta) - g*x^2/(2*speed^2*cos(theta)^2), x, 0, distance);
labels(title(path, "Path of the ball"), "distance (m)", "height (m)")
```

## Can you do better?

The distance is largest when $\sin 2\theta = 1$, so at 45 degrees. With the same speed the ball then reaches

```galileo
best = speed^2/g
```

which is `= round(eval(best), 1)` metres, or `= round(eval(best - distance), 1)` metres more than now. Set `angle = 45`
at the top to see it.

Air resistance is left out. A real ball lands shorter, and its best angle is a little below 45 degrees.
