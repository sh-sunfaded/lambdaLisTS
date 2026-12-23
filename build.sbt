ThisBuild / scalaVersion := "3.9.0"
ThisBuild / version := "0.3.1"
ThisBuild / organization := "lists"

val commonScalacOptions = Seq("-Werror", "-deprecation", "-feature", "-unchecked")

lazy val core = (project in file("lists-core"))
  .settings(
    name := "lists-core",
    scalacOptions ++= commonScalacOptions,
    // core は Warts.unsafe を enforce（Var / Null / Throw / OptionPartial / IterableOps ほか）
    Compile / wartremoverErrors ++= Warts.unsafe,
    libraryDependencies ++= Seq(
      "com.lihaoyi" %% "ujson" % "4.4.3",
      "org.scalatest" %% "scalatest" % "3.2.19" % Test,
      "org.scalacheck" %% "scalacheck" % "1.18.1" % Test,
      "org.scalatestplus" %% "scalacheck-1-18" % "3.2.19.0" % Test
    ),
    Test / fork := true,
    Test / javaOptions ++= Seq("-Xss512m"),
    Test / baseDirectory := (ThisBuild / baseDirectory).value
  )

lazy val cli = (project in file("lists-cli"))
  .dependsOn(core)
  .settings(
    name := "lists-cli",
    scalacOptions ++= commonScalacOptions,
    Compile / wartremoverErrors ++= Warts.unsafe,
    Compile / mainClass := Some("lists.cli.Main"),
    libraryDependencies ++= Seq(
      "org.scalatest" %% "scalatest" % "3.2.19" % Test,
      "com.lihaoyi" %% "ujson" % "4.4.3" % Test
    ),
    Test / fork := true,
    Test / javaOptions ++= Seq("-Xss512m"),
    Test / baseDirectory := (ThisBuild / baseDirectory).value,
    run / fork := true,
    run / javaOptions ++= Seq("-Xss512m")
  )

lazy val root = (project in file("."))
  .aggregate(core, cli)
  .settings(name := "lists", publish / skip := true)
